//! Native evaluation of a circuit over M31: the lowered constraints used by
//! the checker and by witness generation, and the Poseidon2 block steps of
//! the `POS2` macro-instruction.

use crate::circuit::{Applies, Circuit};
use crate::dag::{Dag, D};
use solmath_stark_prover::poseidon24::{external, internal, FINAL, INITIAL, INTERNAL, SHIFTS};

pub(crate) struct LConstraint {
    pub lhs: u32,
    pub rhs: u32,
    pub sel: Option<u32>,
}

pub(crate) struct LDotBlock {
    pub local_sel: u32,
    pub cols: Vec<u32>,
    pub sels: Vec<u32>,
}

pub(crate) struct Lowered {
    pub dag: Dag,
    pub cons: Vec<LConstraint>,
    /// Per Poseidon2 use: block selector and absorbed values.
    pub pos: Vec<(Option<u32>, Vec<u32>)>,
    /// Per `bind_blocks` use: local selector, bound column expressions, term selectors.
    pub dots: Vec<LDotBlock>,
}

impl Circuit {
    pub(crate) fn lowered(&self) -> Lowered {
        let mut dag = Dag::new(self.rows.log);
        dag.logical_rows = self.rows.count() as u32;
        let cons = self
            .constraints
            .iter()
            .map(|c| LConstraint {
                lhs: dag.lower(&c.eq.lhs),
                rhs: dag.lower(&c.eq.rhs),
                sel: match &c.applies {
                    Applies::EveryRow => None,
                    Applies::When(e) => Some(dag.lower(e)),
                },
            })
            .collect();
        let pos = self
            .poseidon
            .iter()
            .map(|u| (u.blocks.as_ref().map(|e| dag.lower(e)), u.absorb.iter().map(|e| dag.lower(e)).collect()))
            .collect();
        let dots = self
            .dot_blocks
            .iter()
            .map(|db| LDotBlock {
                local_sel: dag.lower(&db.local_sel),
                cols: db.cols.iter().map(|e| dag.lower(e)).collect(),
                sels: db.terms.iter().map(|t| dag.lower(&t.selector)).collect(),
            })
            .collect();
        Lowered { dag, cons, pos, dots }
    }
}

impl Lowered {
    /// Leaves (cells and public inputs) reachable from `roots`, in first-seen order.
    pub fn leaves(&self, roots: &[u32]) -> Vec<D> {
        let mut out = Vec::new();
        let mut seen = std::collections::HashSet::new();
        let mut st: Vec<u32> = roots.iter().rev().copied().collect();
        while let Some(i) = st.pop() {
            if !seen.insert(i) {
                continue;
            }
            match self.dag.nodes[i as usize] {
                D::Add(a, b) | D::Sub(a, b) | D::Mul(a, b) => {
                    st.push(b);
                    st.push(a);
                }
                d @ (D::Cell(..) | D::Public(_)) => {
                    if !out.contains(&d) {
                        out.push(d)
                    }
                }
                _ => {}
            }
        }
        out
    }
}

const P: u64 = 0x7fff_ffff;

fn sbox(x: u64) -> u64 {
    let x2 = x * x % P;
    x2 * x2 % P * x % P
}

fn full(s: &mut [u64; 24], rc: &[u32; 24]) {
    for i in 0..24 {
        s[i] = sbox((s[i] + rc[i] as u64) % P);
    }
    external(s);
}

fn partial(s: &mut [u64; 24], rc: u32) {
    s[0] = sbox((s[0] + rc as u64) % P);
    internal(s, &SHIFTS);
}

/// The `POS2` step at local row `l` of a block (AIR-FORMAT.md section 4.7):
/// the expected next-row state and the three partial-round residuals (zero
/// outside the quad rows 2 to 5). `None` at local rows 11 to 15, which the
/// macro-instruction does not constrain.
pub fn pos2_step(l: usize, z: &[u32; 24], x: &[u32], u: &[u32; 3]) -> Option<([u32; 24], [u32; 3])> {
    let mut t: [u64; 24] = std::array::from_fn(|i| z[i] as u64);
    let mut r = [0u64; 3];
    match l {
        0 => {
            for (i, v) in x.iter().enumerate() {
                t[i] = (t[i] + *v as u64) % P;
            }
            external(&mut t);
            full(&mut t, &INITIAL[0]);
            full(&mut t, &INITIAL[1]);
        }
        1 => {
            full(&mut t, &INITIAL[2]);
            full(&mut t, &INITIAL[3]);
        }
        2..=5 => {
            let q = l - 2;
            let rc = |j: usize| INTERNAL[4 * q + j];
            t[0] = sbox((t[0] + rc(0) as u64) % P);
            internal(&mut t, &SHIFTS);
            r[0] = (u[0] as u64 + P - t[0]) % P;
            t[0] = sbox((u[0] as u64 + rc(1) as u64) % P);
            internal(&mut t, &SHIFTS);
            r[1] = (u[1] as u64 + P - t[0]) % P;
            t[0] = sbox((u[1] as u64 + rc(2) as u64) % P);
            internal(&mut t, &SHIFTS);
            r[2] = (u[2] as u64 + P - t[0]) % P;
            t[0] = sbox((u[2] as u64 + rc(3) as u64) % P);
            internal(&mut t, &SHIFTS);
        }
        6..=8 => {
            let m = l - 6;
            partial(&mut t, INTERNAL[16 + 2 * m]);
            partial(&mut t, INTERNAL[17 + 2 * m]);
        }
        9 => {
            full(&mut t, &FINAL[0]);
            full(&mut t, &FINAL[1]);
        }
        10 => {
            full(&mut t, &FINAL[2]);
            full(&mut t, &FINAL[3]);
        }
        _ => return None,
    }
    Some((std::array::from_fn(|i| t[i] as u32), [r[0] as u32, r[1] as u32, r[2] as u32]))
}

/// The sixteen state rows and the partial-round witness rows of one block
/// whose local row 0 holds `z` and whose input lanes receive `x`.
pub fn pos2_block(z: &[u32; 24], x: &[u32]) -> ([[u32; 24]; 16], [[u32; 3]; 16]) {
    let mut st = [[0u32; 24]; 16];
    let mut aux = [[0u32; 3]; 16];
    st[0] = *z;
    // Partial-round witnesses: s_0 after each of the first three partial rounds of a quad row.
    for l in 0..11 {
        let cur = st[l];
        if (2..=5).contains(&l) {
            let q = l - 2;
            let mut t: [u64; 24] = std::array::from_fn(|i| cur[i] as u64);
            for j in 0..3 {
                partial(&mut t, INTERNAL[4 * q + j]);
                aux[l][j] = t[0] as u32;
            }
        }
        let (nx, _) = pos2_step(l, &cur, if l == 0 { x } else { &[] }, &aux[l]).unwrap();
        st[l + 1] = nx;
    }
    for l in 12..16 {
        st[l] = st[11];
    }
    (st, aux)
}
