//! The Poseidon2 unit: one region of 27 columns in which every sixteen-row
//! block is a Poseidon2-24 permutation (the format's `POS2` block), shared
//! by all hashing gadgets of a circuit.
//!
//! The verifier pays about 125,000 compute units (static ceiling) for each
//! `POS2` instruction and several thousand for each committed column, so a
//! circuit should have one unit and route every hash through it. The unit
//! emits one `POS2` over all blocks; gadgets allocate blocks in order and
//! describe each block's input row.
//!
//! # Layout
//!
//! Block `b` occupies rows `16 b .. 16 b + 15`. Local row 0 is the
//! permutation input, local rows 1 to 11 are fixed by `POS2` (row 11 is the
//! output) and the three auxiliary columns carry the partial-round witnesses
//! on local rows 2 to 5. Nothing else is constrained by `POS2`: state lanes on
//! local rows 12 to 15 and auxiliary cells on local rows 0, 1 and 6 to 15 are
//! free cells.
//!
//! The *prelude row* of block `b` is row `16 b - 1` (row 15 of block
//! `b - 1`; for block 0 it is the last row of the trace). From the prelude
//! row, `next()` reads block `b`'s input row, so a constraint on the prelude
//! row can define input lanes as expressions of prelude cells. The free
//! cells of block `b - 1` (local rows 12 to 15) belong to the gadget that
//! allocated block `b`: it uses them to carry block `b - 1`'s output down to
//! the prelude row and to hold the private values it absorbs.
//!
//! # Slots
//!
//! A cell of the unit is given its value by exactly one of:
//!
//! * a constant: a constraint `lane = k` on that row (constraints with the
//!   same lane, local row and value are merged into one constraint over a
//!   row set);
//! * a link: a copy link from another cell;
//! * a free value: no constraint (a private witness value's first home);
//! * a carry: `lane.next = lane` on local rows 11 to 14 of a block, so the
//!   output lane reaches local rows 12 to 15;
//! * an input relation: a constraint on the prelude row defining the input
//!   lane (merged over blocks under one name).
//!
//! Constraints merged over row sets are emitted by [`Poseidon2Unit::finish`],
//! which must be called once after the last gadget and before witness
//! generation, checking or compiling.

use crate::wire::{Wire, WireKind};
use solmath_stark_circuit::{Cell, Circuit, Column, Equation, Expr, Poseidon2Columns, RowCtx};
use std::collections::HashMap;
use std::sync::{Arc, Mutex};

/// A lane of the unit: `0..24` are the state columns, `24..27` the
/// auxiliary columns.
pub type Lane = usize;
/// Number of lanes (state and auxiliary columns).
pub const LANES: usize = 27;

type Calc = Arc<dyn Fn(&mut dyn FnMut(Lane, usize) -> u32, &RowCtx) -> u32 + Send + Sync>;

#[derive(Clone)]
enum Slot {
    Const(u32),
    Free(crate::wire::WireEval),
    /// Link from a cell; the evaluation is used when the source is outside the unit.
    Link(Cell, crate::wire::WireEval),
    /// The output lane of the block, carried down.
    Carry(usize),
    /// A value computed from other unit cells (defined by a relation).
    Calc(Calc),
    /// The value of another unit cell (held equal by a relation added separately).
    Alias(Lane, usize),
}

struct Group {
    name: String,
    eq: Equation,
    rows: Vec<usize>,
}

pub(crate) struct State {
    name: String,
    rows: usize,
    nblocks: usize,
    next_block: usize,
    cols: Poseidon2Columns,
    lane_of: HashMap<usize, Lane>,
    slots: HashMap<(Lane, usize), Slot>,
    homes: HashMap<u64, Cell>,
    homeless: HashMap<u64, String>,
    groups: Vec<Group>,
    group_index: HashMap<String, usize>,
    copy_src: HashMap<usize, u8>,
    copy_dst: HashMap<usize, u8>,
    finished: bool,
    table: Vec<Option<u32>>,
    busy: Vec<bool>,
    zero_block: Option<([[u32; 24]; 16], [[u32; 3]; 16])>,
}

/// The shared Poseidon2 region of a circuit.
#[derive(Clone)]
pub struct Poseidon2Unit {
    pub(crate) st: Arc<Mutex<State>>,
    cols: Poseidon2Columns,
}

impl State {
    fn col(&self, l: Lane) -> Column {
        if l < 24 {
            self.cols.state[l]
        } else {
            self.cols.aux[l - 24]
        }
    }

    fn reset(&mut self) {
        self.table.iter_mut().for_each(|x| *x = None);
        self.busy.iter_mut().for_each(|x| *x = false);
    }

    fn compute_block(&mut self, b: usize, ctx: &RowCtx) {
        let input: [u32; 24] = std::array::from_fn(|j| self.get(j, 16 * b, ctx));
        let (rows, aux) = if input.iter().all(|&x| x == 0) {
            if self.zero_block.is_none() {
                self.zero_block = Some(solmath_stark_circuit::witness::poseidon2_block_rows(&input, &[]));
            }
            self.zero_block.unwrap()
        } else {
            solmath_stark_circuit::witness::poseidon2_block_rows(&input, &[])
        };
        for (r, row) in rows.iter().enumerate().take(12).skip(1) {
            for (j, &v) in row.iter().enumerate() {
                self.table[j * self.rows + 16 * b + r] = Some(v);
            }
        }
        for (r, row) in aux.iter().enumerate().take(6).skip(2) {
            for (j, &v) in row.iter().enumerate() {
                self.table[(24 + j) * self.rows + 16 * b + r] = Some(v);
            }
        }
    }

    fn get(&mut self, l: Lane, r: usize, ctx: &RowCtx) -> u32 {
        let at = l * self.rows + r;
        if let Some(v) = self.table[at] {
            return v;
        }
        let local = r % 16;
        let perm = (l < 24 && (1..=11).contains(&local)) || (l >= 24 && (2..=5).contains(&local));
        if perm {
            self.compute_block(r / 16, ctx);
            return self.table[at].expect("block rows computed");
        }
        assert!(!self.busy[at], "Poseidon2 unit `{}`: cyclic witness dependency at lane {l} row {r}", self.name);
        self.busy[at] = true;
        let v = match self.slots.get(&(l, r)).cloned() {
            None => 0,
            Some(Slot::Const(k)) => k,
            Some(Slot::Free(e)) => e(ctx),
            Some(Slot::Link(src, e)) => match self.lane_of.get(&src.col.index()) {
                Some(&sl) => self.get(sl, src.row, ctx),
                None => e(ctx),
            },
            Some(Slot::Carry(b)) => self.get(l, 16 * b + 11, ctx),
            Some(Slot::Calc(f)) => f(&mut |l2, r2| self.get(l2, r2, ctx), ctx),
            Some(Slot::Alias(l2, r2)) => self.get(l2, r2, ctx),
        };
        self.table[at] = Some(v);
        v
    }
}

impl Poseidon2Unit {
    /// Allocate the unit's 27 columns under `name` and constrain every
    /// sixteen-row block of the trace to be a Poseidon2-24 permutation.
    /// Blocks that no gadget allocates permute the zero state.
    #[track_caller]
    pub fn new(c: &mut Circuit, name: &str) -> Poseidon2Unit {
        let cols = c.poseidon2_columns(name);
        c.poseidon2(cols, None, vec![]);
        let rows = c.rows().count();
        let mut lane_of = HashMap::new();
        for (j, col) in cols.state.iter().enumerate() {
            lane_of.insert(col.index(), j);
        }
        for (j, col) in cols.aux.iter().enumerate() {
            lane_of.insert(col.index(), 24 + j);
        }
        let st = Arc::new(Mutex::new(State {
            name: name.to_string(),
            rows,
            nblocks: rows / 16,
            next_block: 0,
            cols,
            lane_of,
            slots: HashMap::new(),
            homes: HashMap::new(),
            homeless: HashMap::new(),
            groups: Vec::new(),
            group_index: HashMap::new(),
            copy_src: HashMap::new(),
            copy_dst: HashMap::new(),
            finished: false,
            table: vec![None; LANES * rows],
            busy: vec![false; LANES * rows],
            zero_block: None,
        }));
        for l in 0..LANES {
            let col = if l < 24 { cols.state[l] } else { cols.aux[l - 24] };
            let st2 = st.clone();
            c.assign(col, move |ctx| {
                let mut s = st2.lock().unwrap();
                if l == 0 && ctx.row() == 0 {
                    assert!(s.finished, "Poseidon2 unit `{}`: call finish() before witness generation", s.name);
                    s.reset();
                }
                s.get(l, ctx.row(), ctx)
            });
        }
        Poseidon2Unit { st, cols }
    }

    /// The unit's columns.
    pub fn columns(&self) -> Poseidon2Columns {
        self.cols
    }

    /// The column of lane `l` (`0..24` state, `24..27` auxiliary).
    pub fn col(&self, l: Lane) -> Column {
        self.st.lock().unwrap().col(l)
    }

    /// Number of blocks allocated so far.
    pub fn blocks_used(&self) -> usize {
        self.st.lock().unwrap().next_block
    }

    /// Number of blocks in the trace.
    pub fn blocks_total(&self) -> usize {
        self.st.lock().unwrap().nblocks
    }

    /// Allocate the next block. Panics when the trace has no block left.
    pub fn alloc_block(&self) -> usize {
        let mut s = self.st.lock().unwrap();
        assert!(
            s.next_block < s.nblocks,
            "Poseidon2 unit `{}`: all {} blocks are in use; ask for more rows",
            s.name,
            s.nblocks
        );
        s.next_block += 1;
        s.next_block - 1
    }

    /// The prelude row of block `b` (row `16 b - 1`, wrapping to the last row).
    pub fn prelude_row(&self, b: usize) -> usize {
        let rows = self.st.lock().unwrap().rows;
        (16 * b + rows - 1) % rows
    }

    /// Output lane `j` of block `b` (local row 11) as a wire.
    pub fn out(&self, b: usize, j: Lane) -> Wire {
        assert!(j < 24);
        let cell = Cell { col: self.cols.state[j], row: 16 * b + 11 };
        self.cell_wire(cell)
    }

    /// The unit cell `(lane, row)` as a wire whose native value is read
    /// from the unit's witness table.
    pub fn cell_wire(&self, cell: Cell) -> Wire {
        let st = self.st.clone();
        let l = *self.st.lock().unwrap().lane_of.get(&cell.col.index()).expect("not a unit column");
        let row = cell.row;
        Wire::cell(cell, move |ctx| st.lock().unwrap().get(l, row, ctx))
    }

    fn set_slot(s: &mut State, l: Lane, r: usize, slot: Slot) {
        if let Some(_old) = s.slots.insert((l, r), slot) {
            panic!("Poseidon2 unit `{}`: cell lane {l} row {r} is already in use", s.name);
        }
    }

    fn group(s: &mut State, name: String, eq: impl FnOnce() -> Equation, row: usize) {
        if let Some(&i) = s.group_index.get(&name) {
            if !s.groups[i].rows.contains(&row) {
                s.groups[i].rows.push(row);
            }
        } else {
            s.group_index.insert(name.clone(), s.groups.len());
            s.groups.push(Group { name, eq: eq(), rows: vec![row] });
        }
    }

    /// Whether `col` is one of this unit's 24 state columns.
    pub fn is_state_col(&self, col: Column) -> bool {
        self.st.lock().unwrap().lane_of.get(&col.index()).is_some_and(|&l| l < 24)
    }

    /// Whether `w` already has a cell (a [`Wire::cell`] or a private wire
    /// previously stored in this unit).
    pub fn has_cell(&self, w: &Wire) -> bool {
        self.home_cell(w).is_some()
    }

    /// The cell holding `w`, if it is a cell wire or a private wire already
    /// stored in this unit.
    pub fn home_cell(&self, w: &Wire) -> Option<Cell> {
        match w.kind {
            WireKind::Cell(cell) => Some(cell),
            WireKind::Free(id) => self.st.lock().unwrap().homes.get(&id).copied(),
            WireKind::Const(_) => None,
        }
    }

    /// Pick a source cell equal to `src` whose row has fewer than 4 copy
    /// sources so far, carrying an output lane down through local rows 12..15
    /// of its block if needed.
    fn pick_copy_src(&self, src: Cell) -> Cell {
        let s = self.st.lock().unwrap();
        if *s.copy_src.get(&src.row).unwrap_or(&0) < 4 {
            return src;
        }
        let Some(&sl) = s.lane_of.get(&src.col.index()) else {
            return src;
        };
        if sl >= 24 || src.row % 16 != 11 {
            return src;
        }
        let b_src = src.row / 16;
        let already_carried = matches!(s.slots.get(&(sl, 16 * b_src + 12)), Some(Slot::Carry(bb)) if *bb == b_src);
        let can_carry = already_carried || (12..16).all(|k| !s.slots.contains_key(&(sl, 16 * b_src + k)));
        if !can_carry {
            return src;
        }
        let chosen = (12..16)
            .map(|k| 16 * b_src + k)
            .find(|row| *s.copy_src.get(row).unwrap_or(&0) < 4);
        let Some(row) = chosen else {
            return src;
        };
        drop(s);
        self.carry(b_src, sl);
        Cell { col: src.col, row }
    }

    /// Link `src` into unit cell `(l, r)` using a copy link, staging through
    /// local rows 12..15 of the previous block when `r` is a block input row
    /// that already has 4 copy targets.
    #[track_caller]
    fn link_cell(&self, c: &mut Circuit, l: Lane, r: usize, src: Cell, eval: crate::wire::WireEval) {
        let actual_src = self.pick_copy_src(src);
        let mut s = self.st.lock().unwrap();
        let col = s.col(l);
        if r % 16 == 0 && r >= 16 && l < 24 && *s.copy_dst.get(&r).unwrap_or(&0) >= 4 {
            let prev = r / 16 - 1;
            let mut candidate: Option<(Lane, usize)> = None;
            for k in 12..16 {
                if *s.copy_dst.get(&(16 * prev + k)).unwrap_or(&0) >= 4 {
                    continue;
                }
                // Prefer lane `l` so the pass constraint merges into `pass lane l to l`;
                // fall back to any free state lane on `prev` (e.g. when `l` is carrying).
                let sl = std::iter::once(l)
                    .chain((0..24).filter(|&x| x != l))
                    .find(|&x| (k..16).all(|rr| !s.slots.contains_key(&(x, 16 * prev + rr))));
                if let Some(sl) = sl {
                    candidate = Some((sl, k));
                    break;
                }
            }
            if let Some((sl, k)) = candidate {
                let scol = s.col(sl);
                let stage_row = 16 * prev + k;
                Self::set_slot(&mut s, sl, stage_row, Slot::Link(actual_src, eval));
                *s.copy_src.entry(actual_src.row).or_insert(0) += 1;
                *s.copy_dst.entry(stage_row).or_insert(0) += 1;
                for rr in (k + 1)..16 {
                    Self::set_slot(&mut s, sl, 16 * prev + rr, Slot::Alias(sl, stage_row));
                }
                let hname = format!("{}: hold lane {sl}", s.name);
                for rr in k..15 {
                    Self::group(&mut s, hname.clone(), || scol.next().eq(scol.cur()), 16 * prev + rr);
                }
                drop(s);
                c.copy(actual_src, Cell { col: scol, row: stage_row });
                self.define_input(r / 16, l, &format!("pass lane {sl} to {l}"), || col.next().eq(scol.cur()), move |get, p, _| get(sl, p));
                return;
            }
        }
        let here = Cell { col, row: r };
        Self::set_slot(&mut s, l, r, Slot::Link(actual_src, eval));
        *s.copy_src.entry(actual_src.row).or_insert(0) += 1;
        *s.copy_dst.entry(r).or_insert(0) += 1;
        drop(s);
        c.copy(actual_src, here);
    }

    /// Give the unit cell `(l, r)` the value of `w`: a constant is
    /// constrained, a cell is linked, a free value is stored (its first
    /// use) or linked to its first home.
    #[track_caller]
    pub fn place(&self, c: &mut Circuit, l: Lane, r: usize, w: &Wire) {
        let mut s = self.st.lock().unwrap();
        let col = s.col(l);
        let here = Cell { col, row: r };
        match w.kind {
            WireKind::Const(k) => {
                Self::set_slot(&mut s, l, r, Slot::Const(k));
                let name = format!("{}: lane {l} local row {} = {k}", s.name, r % 16);
                Self::group(&mut s, name, || col.eq(k), r);
            }
            WireKind::Cell(src) => {
                if src.col.index() == col.index() && src.row == r {
                    return;
                }
                // An input lane fed by the previous block's output: carry the
                // source lane down to the prelude row and pass it on, instead
                // of a copy link.
                if r % 16 == 0 && r >= 16 {
                    if let Some(&sl) = s.lane_of.get(&src.col.index()) {
                        if sl < 24 && src.row == r - 5 {
                            drop(s);
                            self.carry(r / 16 - 1, sl);
                            let (ci, cl) = (self.col(sl), col);
                            self.define_input(r / 16, l, &format!("pass lane {sl} to {l}"), || cl.next().eq(ci.cur()), move |get, p, _| get(sl, p));
                            return;
                        }
                    }
                }
                drop(s);
                self.link_cell(c, l, r, src, w.eval.clone());
            }
            WireKind::Free(id) => {
                if let Some(where_) = s.homeless.get(&id) {
                    panic!("Poseidon2 unit `{}`: a private value absorbed in a later sponge chunk ({where_}) has no cell of its own and cannot be used again; absorb it in a first chunk or store it first", s.name);
                }
                if let Some(&home) = s.homes.get(&id) {
                    drop(s);
                    self.link_cell(c, l, r, home, w.eval.clone());
                } else {
                    s.homes.insert(id, here);
                    Self::set_slot(&mut s, l, r, Slot::Free(w.eval.clone()));
                }
            }
        }
    }

    /// Carry output lane `l` of block `b` down to local rows 12 to 15 with
    /// the merged constraint `lane.next = lane` on local rows 11 to 14.
    /// Returns the wire at local row 15 (block `b + 1`'s prelude row).
    pub fn carry(&self, b: usize, l: Lane) -> Wire {
        assert!(l < 24);
        {
            let mut s = self.st.lock().unwrap();
            if matches!(s.slots.get(&(l, 16 * b + 12)), Some(Slot::Carry(bb)) if *bb == b) {
                drop(s);
                return self.cell_wire(Cell { col: self.cols.state[l], row: 16 * b + 15 });
            }
            for k in 12..16 {
                Self::set_slot(&mut s, l, 16 * b + k, Slot::Carry(b));
            }
            let col = s.col(l);
            let name = format!("{}: carry lane {l}", s.name);
            for k in 11..15 {
                Self::group(&mut s, name.clone(), || col.next().eq(col.cur()), 16 * b + k);
            }
        }
        self.cell_wire(Cell { col: self.cols.state[l], row: 16 * b + 15 })
    }

    /// Define input lane `l` of block `b` by a constraint on its prelude
    /// row. `eq` is built once per `name` (the same equation for every block
    /// that uses the name) and must read the prelude row with `cur()` and the
    /// input row with `next()`; `calc` computes the lane's witness from unit
    /// cells `(lane, row)`, given the prelude row.
    pub fn define_input(
        &self,
        b: usize,
        l: Lane,
        name: &str,
        eq: impl FnOnce() -> Equation,
        calc: impl Fn(&mut dyn FnMut(Lane, usize) -> u32, usize, &RowCtx) -> u32 + Send + Sync + 'static,
    ) {
        let p = self.prelude_row(b);
        let mut s = self.st.lock().unwrap();
        let f: Calc = Arc::new(move |get, ctx| calc(get, p, ctx));
        Self::set_slot(&mut s, l, 16 * b, Slot::Calc(f));
        let full = format!("{}: {name}", s.name);
        Self::group(&mut s, full, eq, p);
    }

    /// Give cell `(l, r)` a value computed from other unit cells, without a
    /// constraint (the caller adds the relation that defines it).
    pub fn set_calc(&self, l: Lane, r: usize, calc: impl Fn(&mut dyn FnMut(Lane, usize) -> u32, &RowCtx) -> u32 + Send + Sync + 'static) {
        let mut s = self.st.lock().unwrap();
        Self::set_slot(&mut s, l, r, Slot::Calc(Arc::new(calc)));
    }

    /// Give cell `(l, r)` the value of unit cell `(l2, r2)`, without a
    /// constraint (the caller adds the relation that holds them equal).
    pub fn set_alias(&self, l: Lane, r: usize, l2: Lane, r2: usize) {
        let mut s = self.st.lock().unwrap();
        Self::set_slot(&mut s, l, r, Slot::Alias(l2, r2));
    }

    /// Record that the free wire `w` was absorbed without a cell of its own.
    pub(crate) fn mark_homeless(&self, w: &Wire, at: String) {
        if let WireKind::Free(id) = w.kind {
            let mut s = self.st.lock().unwrap();
            if s.homes.contains_key(&id) || s.homeless.contains_key(&id) {
                panic!("Poseidon2 unit `{}`: a private value already used elsewhere cannot be absorbed in a later sponge chunk ({at}) without a cell; use it first here or pass a constant", s.name);
            }
            s.homeless.insert(id, at);
        }
    }

    /// Add a merged constraint `eq` on `row` under `name` (same equation for
    /// every row that uses the name), without defining a witness slot.
    pub fn constrain_on(&self, name: &str, eq: impl FnOnce() -> Equation, row: usize) {
        let mut s = self.st.lock().unwrap();
        let full = format!("{}: {name}", s.name);
        Self::group(&mut s, full, eq, row);
    }

    /// Emit the merged constraints. Each is attached to its row set: the
    /// periodic selector when the set is one local row of every block,
    /// otherwise the sum of the row selectors of its rows.
    #[track_caller]
    pub fn finish(&self, c: &mut Circuit) {
        let mut s = self.st.lock().unwrap();
        assert!(!s.finished, "Poseidon2 unit `{}`: finish() called twice", s.name);
        s.finished = true;
        let nblocks = s.nblocks;
        for g in &s.groups {
            let mut rows = g.rows.clone();
            rows.sort_unstable();
            let sel = row_set(c, &rows, nblocks);
            c.when(sel, g.eq.clone()).named(g.name.clone());
        }
    }
}

/// The selector of a set of distinct rows: 1 on the set and 0 elsewhere.
///
/// The rows are grouped by local row `k = r mod 16`. A group that misses fewer
/// blocks than half the number it covers is written `periodic(4, k)` minus the selectors of
/// the rows it misses; a smaller group is the sum of its rows' selectors.
/// Both forms equal the indicator of the group, and the groups are disjoint.
pub fn row_set(c: &Circuit, rows: &[usize], nblocks: usize) -> Expr {
    let mut by_local: std::collections::BTreeMap<usize, Vec<usize>> = std::collections::BTreeMap::new();
    for &r in rows {
        by_local.entry(r % 16).or_default().push(r / 16);
    }
    let mut sel: Option<Expr> = None;
    let mut add = |t: Expr| {
        sel = Some(match sel.take() {
            None => t,
            Some(s) => s + t,
        })
    };
    for (k, blocks) in by_local {
        if nblocks > 1 && 2 * (nblocks - blocks.len()) < blocks.len() {
            let mut t = c.periodic(4, k);
            for b in 0..nblocks {
                if !blocks.contains(&b) {
                    t = t - c.row(16 * b + k);
                }
            }
            add(t);
        } else {
            for b in blocks {
                add(c.row(16 * b + k));
            }
        }
    }
    sel.expect("empty row set")
}
