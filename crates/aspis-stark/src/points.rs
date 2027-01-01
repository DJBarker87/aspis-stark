//! Opening points derived from the sumcheck point.

use crate::config::RowOffset;
use crate::field::F;

/// Writes into `out` the opening point of `offset` for the sumcheck point `alpha`
/// (`alpha[0]` is the most significant row bit; `out.len() == alpha.len()`).
pub fn opening_point(offset: RowOffset, alpha: &[F], out: &mut [F]) {
    let n = alpha.len();
    let mut i = 0;
    while i < n {
        out[i] = alpha[i];
        i += 1;
    }
    match offset {
        RowOffset::Current => {}
        RowOffset::Next => {
            // successor[c] = bit + carry - 2 * bit * carry, from the least significant coordinate.
            let mut carry = F::ONE;
            let mut c = n;
            while c > 0 {
                c -= 1;
                let bit = alpha[c];
                let bc = bit.mul(carry);
                out[c] = bit.add(carry).sub(bc.add(bc));
                carry = bc;
            }
        }
        RowOffset::Xor(mask) => {
            let mut k = 0;
            while k < n {
                if (mask >> k) & 1 != 0 {
                    let c = n - 1 - k;
                    out[c] = F::ONE.sub(alpha[c]);
                }
                k += 1;
            }
        }
    }
}
