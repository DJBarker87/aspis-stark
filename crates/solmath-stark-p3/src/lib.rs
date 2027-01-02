//! Compiles Plonky3 `Air` descriptions over Mersenne-31 into solmath-stark
//! circuits.
//!
//! [`translate`] runs the AIR's `eval` with Plonky3's `SymbolicAirBuilder`
//! and turns every recorded constraint into a `solmath-stark-circuit`
//! constraint that holds on every row; [`trace_from_matrix`] converts a
//! Plonky3 trace. Compilation, parameter choice, the checker, proving and
//! verification are those of `solmath-stark-circuit`.
//!
//! Equivalence: for a trace `T` of `2^n` rows (n even, `8 <= n <= 20`) and
//! public values `pv`, `T` satisfies the compiled description at every row
//! (every constraint lane vanishes at the row's Boolean point) if and only
//! if Plonky3's `check_all_constraints(air, T, pv)` reports no failure.
//! Both evaluate each constraint polynomial with the current row, the next
//! row taken cyclically (row 0 after the last row), `is_first_row = [r = 0]`,
//! `is_last_row = [r = 2^n - 1]`, `is_transition = [r != 2^n - 1]`, periodic
//! column `j` equal to `col_j[r mod len_j]`, and the public boundary cells
//! of `public_boundary_io` compared with their public values.

use solmath_stark_circuit::{Circuit, Column, Expr, PublicInput, Trace};
use p3_air::symbolic::{get_all_symbolic_constraints, AirLayout, BaseEntry, BaseLeaf, SymbolicAirBuilder, SymbolicExpr, SymbolicExpression};
use p3_air::{Air, BaseAir, BoundaryEnd};
use p3_field::PrimeField32;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;
use p3_mersenne_31::Mersenne31;
use std::collections::HashMap;

pub use solmath_stark_circuit;
pub use p3_mersenne_31;

/// A Plonky3 AIR as a solmath-stark circuit.
pub struct Translated {
    pub circuit: Circuit,
    /// Circuit column of each Plonky3 main-trace column.
    pub columns: Vec<Column>,
    /// Circuit public input of each Plonky3 public value.
    pub publics: Vec<PublicInput>,
    /// Number of constraints `eval` recorded.
    pub n_constraints: usize,
}

/// Why an AIR cannot be translated. `Display` names the construct.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum P3Error {
    /// The AIR has preprocessed columns: the solmath-stark format has no
    /// verifier-fixed columns.
    Preprocessed { width: usize },
    /// The AIR records extension-field constraints (permutation or lookup
    /// arguments): the format's copy check does not carry them.
    ExtensionConstraints { count: usize },
    /// A periodic column whose period the format's periodic selectors cannot express.
    Periodic { index: usize, len: usize },
    /// The AIR reports `assumes_boolean_trace`: it is sound only under a
    /// commitment to bits, and the solmath-stark trace commits field elements.
    BooleanTrace,
    /// The row count is not an admissible solmath-stark size.
    Rows { rows: usize },
    /// The trace matrix does not match the translated AIR.
    Trace(String),
}

impl std::fmt::Display for P3Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            P3Error::Preprocessed { width } => write!(
                f,
                "the AIR has {width} preprocessed columns; the solmath-stark format has no columns fixed by the verifier, so preprocessed traces are not supported"
            ),
            P3Error::ExtensionConstraints { count } => write!(
                f,
                "the AIR records {count} extension-field constraints (permutation or lookup arguments); the solmath-stark format's copy check does not express them"
            ),
            P3Error::Periodic { index, len } => write!(
                f,
                "periodic column {index} has period {len}; supported periods are powers of two from 1 to 1024 that divide the row count"
            ),
            P3Error::BooleanTrace => write!(
                f,
                "the AIR reports assumes_boolean_trace: it is sound only when every trace cell is a bit, which its constraints do not enforce, and the solmath-stark trace commits field elements"
            ),
            P3Error::Rows { rows } => write!(
                f,
                "{rows} rows: a solmath-stark trace has 2^n rows with n even and 8 <= n <= 20 (256, 1024, 4096, ...); generate the Plonky3 trace at one of these heights, since padding changes which row is the last"
            ),
            P3Error::Trace(s) => write!(f, "{s}"),
        }
    }
}

fn admissible(rows: usize) -> Option<u8> {
    if !rows.is_power_of_two() {
        return None;
    }
    let n = rows.trailing_zeros() as u8;
    (n % 2 == 0 && (8..=20).contains(&n)).then_some(n)
}

struct Tr<'a> {
    c: &'a mut Circuit,
    cols: &'a [Column],
    pubs: &'a [PublicInput],
    periodic: &'a [Expr],
    memo: HashMap<usize, Expr>,
}

impl Tr<'_> {
    fn go(&mut self, e: &SymbolicExpression<Mersenne31>) -> Expr {
        let key = e as *const _ as usize;
        if let Some(x) = self.memo.get(&key) {
            return x.clone();
        }
        let x = match e {
            SymbolicExpr::Leaf(l) => match l {
                BaseLeaf::Constant(k) => Expr::constant(k.as_canonical_u32()),
                BaseLeaf::IsFirstRow => self.c.first_row(),
                BaseLeaf::IsLastRow => self.c.last_row(),
                BaseLeaf::IsTransition => self.c.transition(),
                BaseLeaf::Variable(v) => match v.entry {
                    BaseEntry::Main { offset: 0 } => self.cols[v.index].cur(),
                    BaseEntry::Main { offset: _ } => self.cols[v.index].next(),
                    BaseEntry::Public => self.pubs[v.index].expr(),
                    BaseEntry::Periodic => self.periodic[v.index].clone(),
                    BaseEntry::Preprocessed { .. } => unreachable!("rejected before translation"),
                },
            },
            SymbolicExpr::Add { x, y, .. } => {
                let (a, b) = (self.go(x), self.go(y));
                a + b
            }
            SymbolicExpr::Sub { x, y, .. } => {
                let (a, b) = (self.go(x), self.go(y));
                a - b
            }
            SymbolicExpr::Mul { x, y, .. } => {
                let (a, b) = (self.go(x), self.go(y));
                a * b
            }
            SymbolicExpr::Neg { x, .. } => -self.go(x),
        };
        self.memo.insert(key, x.clone());
        x
    }
}

/// Translate `air` for traces of `rows` rows.
pub fn translate<A>(air: &A, rows: usize) -> Result<Translated, P3Error>
where
    A: Air<SymbolicAirBuilder<Mersenne31>> + BaseAir<Mersenne31>,
{
    let n = admissible(rows).ok_or(P3Error::Rows { rows })?;
    if air.assumes_boolean_trace() {
        return Err(P3Error::BooleanTrace);
    }
    let layout = AirLayout::from_air(air);
    if layout.preprocessed_width > 0 {
        return Err(P3Error::Preprocessed { width: layout.preprocessed_width });
    }
    let (base, ext) = get_all_symbolic_constraints::<Mersenne31, Mersenne31, A>(air, layout);
    if !ext.is_empty() {
        return Err(P3Error::ExtensionConstraints { count: ext.len() });
    }
    let mut c = Circuit::new(solmath_stark_circuit::rows(rows));
    let cols: Vec<Column> = (0..layout.main_width).map(|i| c.column(&format!("main[{i}]"))).collect();
    let pubs: Vec<PublicInput> = (0..layout.num_public_values).map(|i| c.public_input(&format!("public[{i}]"))).collect();
    // Periodic column j: sum over residues r of col_j[r] * [row mod len = r].
    let mut periodic = Vec::new();
    for (j, col) in air.periodic_columns().iter().enumerate() {
        let len = col.len();
        if !len.is_power_of_two() || len > 1024 || len > rows {
            return Err(P3Error::Periodic { index: j, len });
        }
        let k = len.trailing_zeros() as u8;
        let mut e = Expr::zero();
        if k == 0 {
            e = Expr::constant(col[0].as_canonical_u32());
        } else {
            for (r, v) in col.iter().enumerate() {
                let v = v.as_canonical_u32();
                if v != 0 {
                    e = e + Expr::constant(v) * c.periodic(k, r);
                }
            }
        }
        periodic.push(e);
    }
    let _ = n;
    let exprs: Vec<Expr> = {
        let mut t = Tr { c: &mut c, cols: &cols, pubs: &pubs, periodic: &periodic, memo: HashMap::new() };
        base.iter().map(|e| t.go(e)).collect()
    };
    for (i, e) in exprs.into_iter().enumerate() {
        c.on_every_row(e.eq(0u32)).origin(format!("Plonky3 constraint {i}"));
    }
    for b in air.public_boundary_io() {
        let row = match b.end {
            BoundaryEnd::First => 0,
            BoundaryEnd::Last => rows - 1,
        };
        c.on_row(row, cols[b.column].eq(pubs[b.public_value])).origin("Plonky3 public_boundary_io");
    }
    Ok(Translated { circuit: c, columns: cols, publics: pubs, n_constraints: base.len() })
}

/// Convert a Plonky3 trace (row-major) and public values to a trace of the
/// translated circuit (column-major, canonical `u32`). The height must equal
/// the circuit's row count; Plonky3 traces are not padded here, because
/// padding changes which row is the last.
pub fn trace_from_matrix(t: &Translated, m: &RowMajorMatrix<Mersenne31>, public_values: &[Mersenne31]) -> Result<Trace, P3Error> {
    let rows = t.circuit.rows().count();
    if m.height() != rows {
        return Err(P3Error::Trace(format!("the trace has {} rows and the circuit {rows}", m.height())));
    }
    if m.width() != t.columns.len() {
        return Err(P3Error::Trace(format!("the trace has {} columns and the AIR {}", m.width(), t.columns.len())));
    }
    if public_values.len() != t.publics.len() {
        return Err(P3Error::Trace(format!("{} public values given, the AIR has {}", public_values.len(), t.publics.len())));
    }
    let mut tr = Trace::empty(&t.circuit);
    let w = m.width();
    for (r, row) in m.values.chunks(w).enumerate() {
        for (j, v) in row.iter().enumerate() {
            tr.set(t.columns[j], r, v.as_canonical_u32());
        }
    }
    for (i, v) in public_values.iter().enumerate() {
        tr.set_public(t.publics[i], v.as_canonical_u32());
    }
    Ok(tr)
}

/// Translate `air` and compile it with `params` (automatic when `Params::auto()`).
pub fn compile<A>(air: &A, rows: usize, params: solmath_stark_circuit::Params) -> Result<(Translated, solmath_stark_circuit::Compiled), String>
where
    A: Air<SymbolicAirBuilder<Mersenne31>> + BaseAir<Mersenne31>,
{
    let t = translate(air, rows).map_err(|e| e.to_string())?;
    let k = t.circuit.compile_with(params).map_err(|e| e.to_string())?;
    Ok((t, k))
}
