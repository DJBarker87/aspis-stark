//! Fallible heap allocation (an allocation failure is `Error::Allocation`, not an abort).

use crate::error::Error;
use alloc::vec::Vec;

#[inline(never)]
pub fn filled<T: Copy>(n: usize, v: T) -> Result<Vec<T>, Error> {
    let mut out = Vec::new();
    if out.try_reserve_exact(n).is_err() {
        return Err(Error::Allocation);
    }
    let mut i = 0;
    while i < n {
        out.push(v);
        i += 1;
    }
    Ok(out)
}
