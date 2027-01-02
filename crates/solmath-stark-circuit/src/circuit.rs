//! The circuit under construction: columns, public inputs, constraints,
//! copy links, Poseidon2 blocks and witness rules.

use crate::expr::{Cell, Column, Equation, Expr, PublicInput, Selector};
use crate::witness::{RowCtx, WitnessRule};
use std::panic::Location;

/// The number of trace rows. The compiled trace has `2^n` rows with `n` even
/// and `8 <= n <= 20` (256, 1024, 4096, ..., 1048576 rows); [`rows`] rounds a
/// request up to the next such size.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rows {
    pub(crate) log: u8,
    count: usize,
}

impl Rows {
    pub fn log2(self) -> u8 {
        self.log
    }
    pub fn count(self) -> usize {
        self.count
    }
}

/// At least `r` rows, rounded up to an admissible unmasked size (even `log2` in `8..=20`).
/// Panics above `2^20`.
pub fn rows(r: usize) -> Rows {
    let mut log = 8u8;
    while (1usize << log) < r {
        log += 2;
    }
    assert!(log <= 20, "rows: at most 2^20 rows");
    Rows { log, count: 1 << log }
}

/// Exactly `r` logical rows. Use with `masked(true)`. The compiler adds
/// the required padding and preserves the logical last row.
pub fn active_rows(r: usize) -> Rows {
    assert!((1..1 << 20).contains(&r), "active_rows: expected 1..2^20");
    Rows { log: r.next_power_of_two().ilog2() as u8, count: r }
}

/// Where a constraint applies.
#[derive(Clone, Debug)]
pub enum Applies {
    /// Every row, including the last (where `next()` reads row 0).
    EveryRow,
    /// Rows where the selector expression is nonzero; the compiled constraint
    /// is `selector * (lhs - rhs)`. `on_first_row` is `When(First)` and so on.
    When(Expr),
}

/// One recorded constraint.
#[derive(Clone, Debug)]
pub struct Constraint {
    pub name: String,
    pub location: &'static Location<'static>,
    /// Replaces `location` in reports when set (for constraints produced by
    /// a translator rather than written in Rust).
    pub origin: Option<String>,
    pub eq: Equation,
    pub applies: Applies,
}

/// Handle returned when a constraint is added; `.named(..)` replaces the
/// automatic name (the printed equation).
pub struct ConstraintMut<'a> {
    pub(crate) c: &'a mut Constraint,
}

impl ConstraintMut<'_> {
    pub fn named(self, name: impl Into<String>) -> Self {
        self.c.name = name.into();
        self
    }
    /// Report this text instead of the Rust source location.
    pub fn origin(self, text: impl Into<String>) -> Self {
        self.c.origin = Some(text.into());
        self
    }
}

/// A copy link: the values of `from` and `to` are equal. Compiled to the
/// format's LogUp copy table.
#[derive(Clone, Debug)]
pub struct CopyLink {
    pub name: String,
    pub location: &'static Location<'static>,
    pub from: Cell,
    pub to: Cell,
}

/// A tuple copy link: `from_cols[i]` at `from_row` equals `to_cols[i]` at
/// `to_row` for every `i`, optionally gated by `gate_pub == polarity`.
/// Compiled as a single LogUp tuple entry (`Window::Direct` / `Window::Concat`).
#[derive(Clone, Debug)]
pub struct CopyTupleLink {
    pub name: String,
    pub location: &'static Location<'static>,
    pub from_row: usize,
    pub from_cols: Vec<Column>,
    pub to_row: usize,
    pub to_cols: Vec<Column>,
    /// Optional public-bit gate `(gate_pub, active_when_one)`.
    pub gate: Option<(PublicInput, bool)>,
}

/// The columns of one Poseidon2-24 block region: 24 state columns and three
/// partial-round witness columns, in the sixteen-row layout of the format's
/// `POS2` macro-instruction (AIR-FORMAT.md section 4.7).
#[derive(Clone, Copy, Debug)]
pub struct Poseidon2Columns {
    pub state: [Column; 24],
    pub aux: [Column; 3],
}

/// One use of the `POS2` primitive.
#[derive(Clone, Debug)]
pub struct Poseidon2Use {
    pub name: String,
    pub location: &'static Location<'static>,
    pub cols: Poseidon2Columns,
    /// Block selector: the rows (in units of sixteen-row blocks) where the
    /// permutation constraints apply. `None` means every block.
    pub blocks: Option<Expr>,
    /// Lanes `0..rate` of the input row receive the absorbed values.
    pub rate: u8,
    /// The absorbed values (read at the block's input row), `rate` of them.
    pub absorb: Vec<Expr>,
}

/// One term of a `DOTS` block contraction over `K`-element vectors.
#[derive(Clone, Debug)]
pub enum ScalarBlock<const K: usize> {
    /// `K` consecutive base- or bit-typed public inputs.
    Publics([PublicInput; K]),
    /// `K` M31 constants (stored in the description's constant pool).
    Constants([u32; K]),
}

/// One term passed to [`Circuit::bind_blocks`].
#[derive(Clone, Debug)]
pub struct DotBlockTerm<const K: usize> {
    pub selector: Expr,
    pub block: ScalarBlock<K>,
    /// Optional public-bit gate `(pub_bit, active_when_one)`.
    pub gate: Option<(PublicInput, bool)>,
}

#[derive(Clone, Debug)]
pub(crate) enum ScalarBlockDyn {
    Publics(Vec<PublicInput>),
    Constants(Vec<u32>),
}

#[derive(Clone, Debug)]
pub(crate) struct DotBlockTermDyn {
    pub selector: Expr,
    pub block: ScalarBlockDyn,
    pub gate: Option<(PublicInput, bool)>,
}

/// One recorded `bind_blocks` (`DOTS`) block contraction.
#[derive(Clone, Debug)]
pub struct DotBlock {
    pub name: String,
    pub location: &'static Location<'static>,
    pub local_sel: Expr,
    pub cols: Vec<Expr>,
    pub(crate) terms: Vec<DotBlockTermDyn>,
}

/// Handle returned by [`Circuit::bind_blocks`]; `.named(..)` replaces the automatic name.
pub struct DotBlockMut<'a> {
    pub(crate) b: &'a mut DotBlock,
}

impl DotBlockMut<'_> {
    pub fn named(self, name: impl Into<String>) -> Self {
        self.b.name = name.into();
        self
    }
}

/// Masking layout when `Circuit::masked(true)` is enabled.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MaskLayout {
    /// Active interval `[0, A)` (`FLAG_PREFIX | FLAG_INTERVAL`) with the
    /// smallest trace `N` and largest `A` that the registration rules allow.
    Interval,
    /// Legacy half-trace prefix `[0, N/2)` (`FLAG_PREFIX` only, `active = []`).
    Prefix,
}

/// A circuit: named columns, public inputs and constraints over `rows` rows.
pub struct Circuit {
    pub(crate) rows: Rows,
    pub(crate) masked: bool,
    pub(crate) mask_layout: MaskLayout,
    pub(crate) columns: Vec<String>,
    pub(crate) publics: Vec<String>,
    /// Public-input types (`0` = base M31, `1` = bit in `{0, 1}`).
    pub(crate) pub_types: Vec<u8>,
    pub(crate) constraints: Vec<Constraint>,
    pub(crate) copies: Vec<CopyLink>,
    pub(crate) copy_tuples: Vec<CopyTupleLink>,
    pub(crate) dot_blocks: Vec<DotBlock>,
    pub(crate) poseidon: Vec<Poseidon2Use>,
    pub(crate) witness: Vec<WitnessRule>,
    pub(crate) scope: Vec<String>,
}

impl Circuit {
    pub fn new(rows: Rows) -> Circuit {
        Circuit {
            rows,
            masked: false,
            mask_layout: MaskLayout::Interval,
            columns: Vec::new(),
            publics: Vec::new(),
            pub_types: Vec::new(),
            constraints: Vec::new(),
            copies: Vec::new(),
            copy_tuples: Vec::new(),
            dot_blocks: Vec::new(),
            poseidon: Vec::new(),
            witness: Vec::new(),
            scope: Vec::new(),
        }
    }

    /// Enable or disable witness masking (`FLAG_PREFIX`, format version 2).
    ///
    /// By default (`MaskLayout::Interval`), the compiler gates the logical
    /// rows inside a public active interval `[0, A)` (`FLAG_INTERVAL`) and
    /// chooses the smallest admissible trace with the largest `A` allowed by
    /// the registration rules. Use [`Circuit::masked_prefix`] or
    /// [`Circuit::compile_prefix`] to explicitly select the legacy half-trace
    /// prefix layout (`A = N/2`).
    pub fn masked(&mut self, on: bool) -> &mut Self {
        self.masked = on;
        self
    }

    /// Enable or disable explicit legacy prefix masking (`FLAG_PREFIX` only,
    /// `A = N/2`, no `FLAG_INTERVAL` suffix).
    pub fn masked_prefix(&mut self, on: bool) -> &mut Self {
        self.masked = on;
        self.mask_layout = if on { MaskLayout::Prefix } else { MaskLayout::Interval };
        self
    }

    /// Whether witness masking (`FLAG_PREFIX`) is enabled on this circuit.
    pub fn is_masked(&self) -> bool {
        self.masked
    }

    /// Active masking layout (`MaskLayout::Interval` by default).
    pub fn mask_layout(&self) -> MaskLayout {
        self.mask_layout
    }

    /// Active circuit rows.
    pub fn rows(&self) -> Rows {
        self.rows
    }

    /// Minimum trace size before degree and observation checks.
    /// The compiled report gives the size after parameter selection.
    pub fn trace_rows(&self) -> Rows {
        if !self.masked { return self.rows; }
        let mut log = 8;
        while (1usize << log) <= self.rows.count() { log += 2; }
        Rows { log, count: 1 << log }
    }

    fn scoped(&self, name: &str) -> String {
        let mut s = String::new();
        for p in &self.scope {
            s.push_str(p);
            s.push('.');
        }
        s.push_str(name);
        s
    }

    // ---- columns and public inputs ----

    /// A new base-field column. The name is prefixed by the current scope
    /// (`"merkle.sibling"`); names must be unique.
    pub fn column(&mut self, name: &str) -> Column {
        let full = self.scoped(name);
        assert!(!self.columns.contains(&full), "column `{full}` already exists");
        self.columns.push(full);
        Column { id: self.columns.len() as u32 - 1 }
    }

    /// `N` new columns named `name[0]`, ..., `name[N-1]`.
    pub fn columns<const N: usize>(&mut self, name: &str) -> [Column; N] {
        std::array::from_fn(|i| self.column(&format!("{name}[{i}]")))
    }

    /// The column with this full name, if any.
    pub fn column_by_name(&self, name: &str) -> Option<Column> {
        self.columns.iter().position(|c| c == name).map(|i| Column { id: i as u32 })
    }

    /// The name of a column (with its scope prefix).
    pub fn column_name(&self, c: Column) -> &str {
        &self.columns[c.index()]
    }

    /// A new public input (an M31 value).
    pub fn public_input(&mut self, name: &str) -> PublicInput {
        let full = self.scoped(name);
        assert!(!self.publics.contains(&full), "public input `{full}` already exists");
        self.publics.push(full);
        self.pub_types.push(0);
        PublicInput { id: self.publics.len() as u32 - 1 }
    }

    /// A new bit-typed public input constrained by the verifier core to lie in `{0, 1}`.
    /// Expressions branching on it (`bit ? a : b`, `bit * x`, `(1 - bit) * x`) lower to `SEL`.
    pub fn public_bit(&mut self, name: &str) -> PublicInput {
        let full = self.scoped(name);
        assert!(!self.publics.contains(&full), "public input `{full}` already exists");
        self.publics.push(full);
        self.pub_types.push(1);
        PublicInput { id: self.publics.len() as u32 - 1 }
    }

    /// `N` new public inputs named `pub0`, `pub1`, ... (numbered across the circuit).
    pub fn public_inputs<const N: usize>(&mut self) -> [PublicInput; N] {
        std::array::from_fn(|_| {
            let k = self.publics.len();
            self.public_input(&format!("pub{k}"))
        })
    }

    // ---- selectors ----

    pub fn first_row(&self) -> Expr {
        Expr::selector(Selector::First)
    }
    pub fn last_row(&self) -> Expr {
        Expr::selector(Selector::Last)
    }
    /// 1 on every row except the last.
    pub fn transition(&self) -> Expr {
        Expr::selector(Selector::Transition)
    }
    /// 1 on row `r` only.
    pub fn row(&self, r: usize) -> Expr {
        assert!(r < self.rows.count(), "row {r} out of range");
        Expr::selector(Selector::Row(r as u32))
    }
    /// 1 on the rows `r` with `r mod 2^log_period = residue`.
    pub fn periodic(&self, log_period: u8, residue: usize) -> Expr {
        assert!(log_period >= 1 && log_period <= 10 && log_period <= self.rows.log);
        assert!(residue < (1usize << log_period));
        Expr::selector(Selector::Periodic { log_period, residue: residue as u16 })
    }

    // ---- constraints ----

    fn push(&mut self, eq: Equation, applies: Applies, location: &'static Location<'static>) -> ConstraintMut<'_> {
        let name = crate::display::equation(self, &eq);
        self.constraints.push(Constraint { name, location, origin: None, eq, applies });
        ConstraintMut { c: self.constraints.last_mut().unwrap() }
    }

    /// `eq` on row 0.
    #[track_caller]
    pub fn on_first_row(&mut self, eq: Equation) -> ConstraintMut<'_> {
        self.push(eq, Applies::When(Expr::selector(Selector::First)), Location::caller())
    }
    /// `eq` on the last row.
    #[track_caller]
    pub fn on_last_row(&mut self, eq: Equation) -> ConstraintMut<'_> {
        self.push(eq, Applies::When(Expr::selector(Selector::Last)), Location::caller())
    }
    /// `eq` on every row except the last, so `next()` never wraps.
    #[track_caller]
    pub fn on_transition(&mut self, eq: Equation) -> ConstraintMut<'_> {
        self.push(eq, Applies::When(Expr::selector(Selector::Transition)), Location::caller())
    }
    /// `eq` on every row; at the last row `next()` reads row 0.
    #[track_caller]
    pub fn on_every_row(&mut self, eq: Equation) -> ConstraintMut<'_> {
        self.push(eq, Applies::EveryRow, Location::caller())
    }
    /// `eq` on row `r`.
    #[track_caller]
    pub fn on_row(&mut self, r: usize, eq: Equation) -> ConstraintMut<'_> {
        let s = self.row(r);
        self.push(eq, Applies::When(s), Location::caller())
    }
    /// `selector * (lhs - rhs) = 0` on every row. The selector may be any
    /// expression (a column, a product of selectors, a public bit, ...); it
    /// counts towards the constraint degree.
    #[track_caller]
    pub fn when(&mut self, selector: impl Into<Expr>, eq: Equation) -> ConstraintMut<'_> {
        self.push(eq, Applies::When(selector.into()), Location::caller())
    }

    // ---- copy links ----

    /// The cells `from` and `to` hold equal values.
    #[track_caller]
    pub fn copy(&mut self, from: Cell, to: Cell) {
        let location = Location::caller();
        let name = format!(
            "copy {}[{}] -> {}[{}]",
            self.column_name(from.col),
            from.row,
            self.column_name(to.col),
            to.row
        );
        self.copies.push(CopyLink { name, location, from, to });
    }

    /// Require `from_cols[i]` at `from_row` to equal `to_cols[i]` at `to_row`
    /// for every `i`, compiled as one LogUp tuple link.
    #[track_caller]
    pub fn copy_tuple(
        &mut self,
        from_row: usize,
        from_cols: &[Column],
        to_row: usize,
        to_cols: &[Column],
    ) {
        self.push_copy_tuple(None, from_row, from_cols, to_row, to_cols, Location::caller());
    }

    /// Same as [`Circuit::copy_tuple`], gated by `gate_pub == polarity` (when
    /// `polarity` is `true`, active when `gate_pub == 1`; when `false`, active
    /// when `gate_pub == 0`). Marks `gate_pub` as bit-typed in the compiled AIR.
    #[track_caller]
    pub fn copy_tuple_when(
        &mut self,
        gate_pub: PublicInput,
        polarity: bool,
        from_row: usize,
        from_cols: &[Column],
        to_row: usize,
        to_cols: &[Column],
    ) {
        self.push_copy_tuple(Some((gate_pub, polarity)), from_row, from_cols, to_row, to_cols, Location::caller());
    }

    fn push_copy_tuple(
        &mut self,
        gate: Option<(PublicInput, bool)>,
        from_row: usize,
        from_cols: &[Column],
        to_row: usize,
        to_cols: &[Column],
        location: &'static Location<'static>,
    ) {
        assert!(!from_cols.is_empty(), "copy_tuple: column slice must be non-empty");
        assert_eq!(from_cols.len(), to_cols.len(), "copy_tuple: from_cols and to_cols must have equal length");
        assert!(from_cols.len() <= 64, "copy_tuple: tuple length exceeds format limit of 64");
        let name = match gate {
            None => format!(
                "copy_tuple ({}..{})[{}] -> ({}..{})[{}]",
                self.column_name(from_cols[0]),
                from_cols.len(),
                from_row,
                self.column_name(to_cols[0]),
                to_cols.len(),
                to_row
            ),
            Some((p, pol)) => format!(
                "copy_tuple_when ({} == {}) ({}..{})[{}] -> ({}..{})[{}]",
                self.publics[p.index()],
                u8::from(pol),
                self.column_name(from_cols[0]),
                from_cols.len(),
                from_row,
                self.column_name(to_cols[0]),
                to_cols.len(),
                to_row
            ),
        };
        self.copy_tuples.push(CopyTupleLink {
            name,
            location,
            from_row,
            from_cols: from_cols.to_vec(),
            to_row,
            to_cols: to_cols.to_vec(),
            gate,
        });
    }

    /// Bind `cols[j]` (for `j < K`) to `block[j]` on every open term's
    /// selector row:
    /// `local_sel * (sum_{t open} selector_t * cols[j] - sum_{t open} selector_t * block_t[j]) = 0`,
    /// compiled to one `DOTS` instruction (`flags = 1`) and `ceil(K / 4)` packed lanes.
    ///
    /// Public blocks must consist of `K` consecutive public inputs (`1 <= K <= 16`).
    /// Any gate public input is marked bit-typed in the compiled AIR.
    #[track_caller]
    pub fn bind_blocks<const K: usize>(
        &mut self,
        local_sel: Expr,
        cols: [Expr; K],
        terms: &[DotBlockTerm<K>],
    ) -> DotBlockMut<'_> {
        assert!((1..=16).contains(&K), "bind_blocks: 1 <= K <= 16");
        assert!(!terms.is_empty(), "bind_blocks: at least one term is required");
        assert!(terms.len() <= 255, "bind_blocks: at most 255 terms per DOTS instruction");
        let location = Location::caller();
        let dyn_terms: Vec<DotBlockTermDyn> = terms
            .iter()
            .map(|t| DotBlockTermDyn {
                selector: t.selector.clone(),
                block: match &t.block {
                    ScalarBlock::Publics(ps) => {
                        let p0 = ps[0].index();
                        for (i, p) in ps.iter().enumerate() {
                            assert_eq!(
                                p.index(),
                                p0 + i,
                                "bind_blocks: ScalarBlock::Publics must be consecutive public inputs"
                            );
                        }
                        ScalarBlockDyn::Publics(ps.to_vec())
                    }
                    ScalarBlock::Constants(cs) => ScalarBlockDyn::Constants(cs.iter().map(|&v| v % crate::expr::P).collect()),
                },
                gate: t.gate,
            })
            .collect();
        let idx = self.dot_blocks.len();
        let name = self.scoped(&format!("bind_blocks[{idx}]"));
        self.dot_blocks.push(DotBlock {
            name,
            location,
            local_sel,
            cols: cols.into_iter().collect(),
            terms: dyn_terms,
        });
        DotBlockMut { b: self.dot_blocks.last_mut().unwrap() }
    }

    // ---- Poseidon2 primitive ----

    /// Allocate the 27 columns of a Poseidon2-24 block region under `name`.
    pub fn poseidon2_columns(&mut self, name: &str) -> Poseidon2Columns {
        self.scope(name, |c| Poseidon2Columns { state: c.columns("state"), aux: c.columns("aux") })
    }

    /// Emit the format's `POS2` macro-instruction over `cols`: in every
    /// sixteen-row block selected by `blocks` (all blocks when `None`), local
    /// row 0 holds the input (plus `absorb` on lanes `0..absorb.len()`), and
    /// local row 11 holds the Poseidon2-24 permutation of it.
    /// The witness side is [`crate::witness::poseidon2_block_rows`].
    #[track_caller]
    pub fn poseidon2(&mut self, cols: Poseidon2Columns, blocks: Option<Expr>, absorb: Vec<Expr>) {
        assert!(absorb.len() <= 24);
        let location = Location::caller();
        let name = self.scoped("poseidon2");
        self.poseidon.push(Poseidon2Use { name, location, cols, blocks, rate: absorb.len() as u8, absorb });
    }

    // ---- gadget scopes ----

    /// Run `f` with `name` pushed on the scope, so columns and public inputs
    /// it creates are named `name.*`. Gadgets use this to namespace their columns.
    pub fn scope<R>(&mut self, name: &str, f: impl FnOnce(&mut Circuit) -> R) -> R {
        self.scope.push(name.to_string());
        let r = f(self);
        self.scope.pop();
        r
    }

    // ---- witness rules ----

    /// Fill `col` row by row with `f`, in row order. `f` sees the inputs, the
    /// public inputs and every value already assigned (this row's earlier
    /// columns in rule order, and all earlier rows).
    pub fn assign(&mut self, col: Column, f: impl Fn(&RowCtx) -> u32 + 'static) {
        self.witness.push(WitnessRule::Assign { col, f: Box::new(f) });
    }

    /// A private input to witness generation (not a public input and not a
    /// column), read by `assign` closures through `RowCtx::input`.
    pub fn private_input(&mut self, name: &str) -> String {
        let full = self.scoped(name);
        self.witness.push(WitnessRule::Input { name: full.clone() });
        full
    }

    /// Read-only views for the compiler, checker and reports.
    pub fn constraints(&self) -> &[Constraint] {
        &self.constraints
    }
    pub fn copies(&self) -> &[CopyLink] {
        &self.copies
    }
    pub fn copy_tuples(&self) -> &[CopyTupleLink] {
        &self.copy_tuples
    }
    pub fn dot_blocks(&self) -> &[DotBlock] {
        &self.dot_blocks
    }
    pub fn poseidon2_uses(&self) -> &[Poseidon2Use] {
        &self.poseidon
    }
    pub fn column_names(&self) -> &[String] {
        &self.columns
    }
    pub fn public_names(&self) -> &[String] {
        &self.publics
    }
    pub fn public_types(&self) -> &[u8] {
        &self.pub_types
    }
}
