//! Diagnostic for the ungated DSL lowering. The result has no wire encoding.
use super::{node_support, Circuit, D};
use std::collections::HashMap;

impl Circuit {
    /// Conservative free rows by base column for the unmasked compilation.
    /// Copy helpers have empty free sets because copy_finish uses act = ONE.
    /// This diagnostic assumes the same lowering as compile(), including POS2.
    #[doc(hidden)]
    pub fn free_base_rows(&self) -> Vec<Vec<bool>> {
        assert!(!self.is_masked());
        let n = self.rows().count();
        let low = self.lowered();
        let mut free = vec![vec![true; n]; self.column_names().len()];
        let mut memo = HashMap::new();
        let mut support = |id| node_support(&low.dag, id, n / 64, &mut memo).bits;
        let contains = |bits: &[u64], r: usize| bits[r / 64] >> (r % 64) & 1 != 0;
        let mark = |free: &mut [Vec<bool>], roots: &[u32], r: usize| {
            for d in low.leaves(roots) {
                if let D::Cell(c, offset) = d {
                    free[c as usize][(r + offset as usize) % n] = false;
                }
            }
        };
        for c in &low.cons {
            let rows = c.sel.map(&mut support);
            for r in 0..n {
                if rows.as_ref().is_none_or(|b| contains(b, r)) {
                    if let Some(s) = c.sel {
                        mark(&mut free, &[s], r);
                    }
                    mark(&mut free, &[c.lhs, c.rhs], r);
                }
            }
        }
        for d in &low.dots {
            let local = support(d.local_sel);
            for &s in &d.sels {
                let term = support(s);
                for r in 0..n {
                    if contains(&local, r) && contains(&term, r) {
                        mark(&mut free, &[d.local_sel, s], r);
                        mark(&mut free, &d.cols, r);
                    }
                }
            }
        }
        // Make the implicit current/next reads of the macro explicit.
        for (u, (block, absorb)) in self.poseidon2_uses().iter().zip(&low.pos) {
            let rows = block.map(&mut support);
            for r in 0..n {
                if r % 16 > 10 || rows.as_ref().is_some_and(|b| !contains(b, r)) {
                    continue;
                }
                if let Some(s) = block {
                    mark(&mut free, &[*s], r);
                }
                if r % 16 == 0 {
                    mark(&mut free, absorb, r);
                }
                for c in u.cols.state {
                    free[c.index()][r] = false;
                    free[c.index()][r + 1] = false;
                }
                if (2..=5).contains(&(r % 16)) {
                    for c in u.cols.aux {
                        free[c.index()][r] = false;
                    }
                }
            }
        }
        for link in self.copies() {
            for cell in [link.from, link.to] {
                free[cell.col.index()][cell.row] = false;
            }
        }
        for link in self.copy_tuples() {
            for (columns, r) in [
                (&link.from_cols, link.from_row),
                (&link.to_cols, link.to_row),
            ] {
                for c in columns {
                    free[c.index()][r] = false;
                }
            }
        }
        free
    }
}
