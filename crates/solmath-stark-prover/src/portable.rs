//! Target-portable clock and range-parallelism helpers so `solmath-stark-prover`
//! compiles directly for `wasm32-unknown-unknown` (single-threaded by default, or
//! with `--features threads` over rayon).

#[cfg(not(target_arch = "wasm32"))]
pub use std::time::Instant;

/// A clock that always reads zero: `wasm32-unknown-unknown` has no monotonic clock in `std`.
#[cfg(target_arch = "wasm32")]
#[derive(Clone, Copy, Debug)]
pub struct Instant;

#[cfg(target_arch = "wasm32")]
impl Instant {
    pub fn now() -> Instant {
        Instant
    }
    pub fn elapsed(&self) -> core::time::Duration {
        core::time::Duration::ZERO
    }
}

#[cfg(any(
    all(not(target_arch = "wasm32"), not(feature = "serial")),
    all(target_arch = "wasm32", feature = "threads")
))]
fn split(count: usize, parts: usize) -> (usize, usize) {
    let parts = parts.min(count.max(1)).max(1);
    (parts, (count + parts - 1) / parts)
}

/// Sequential twin of [`par_ranges`]: runs one range `[0, count)` without
/// spawning threads. Translates directly in Charon/Aeneas without an opaque
/// concurrency boundary.
pub fn par_ranges_seq<R, Fun: Fn(usize, usize) -> R>(count: usize, f: Fun) -> Vec<R> {
    let mut out = Vec::with_capacity(1);
    out.push(f(0, count));
    out
}

/// Splits `0..count` over the available cores and runs `f(lo, hi)` on each part.
#[cfg(all(not(target_arch = "wasm32"), not(feature = "serial")))]
pub fn par_ranges<R: Send, Fun: Fn(usize, usize) -> R + Sync>(count: usize, f: Fun) -> Vec<R> {
    let threads = std::thread::available_parallelism().map(|v| v.get()).unwrap_or(1).min(16);
    let (parts, chunk) = split(count, threads);
    std::thread::scope(|s| {
        let f = &f;
        let handles: Vec<_> = (0..parts).map(|p| s.spawn(move || f(p * chunk, ((p + 1) * chunk).min(count)))).collect();
        handles.into_iter().map(|h| h.join().expect("worker")).collect()
    })
}

/// Sequential native mode (`--features serial`): delegates to [`par_ranges_seq`].
#[cfg(all(not(target_arch = "wasm32"), feature = "serial"))]
pub fn par_ranges<R: Send, Fun: Fn(usize, usize) -> R + Sync>(count: usize, f: Fun) -> Vec<R> {
    par_ranges_seq(count, f)
}

/// Single-threaded wasm32: runs one range `[0, count)` sequentially.
#[cfg(all(target_arch = "wasm32", not(feature = "threads")))]
pub fn par_ranges<R: Send, Fun: Fn(usize, usize) -> R + Sync>(count: usize, f: Fun) -> Vec<R> {
    par_ranges_seq(count, f)
}

/// Threaded wasm32: runs the parts on the rayon thread pool.
#[cfg(all(target_arch = "wasm32", feature = "threads"))]
pub fn par_ranges<R: Send, Fun: Fn(usize, usize) -> R + Sync>(count: usize, f: Fun) -> Vec<R> {
    use rayon::prelude::*;
    let (parts, chunk) = split(count, rayon::current_num_threads().min(16));
    (0..parts).into_par_iter().map(|p| f(p * chunk, ((p + 1) * chunk).min(count))).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn par_ranges_matches_par_ranges_seq() {
        let mut counts: Vec<usize> = (0..=257).collect();
        counts.push(1024);
        for count in counts {
            let par_vec: Vec<u64> = par_ranges(count, |lo, hi| {
                (lo..hi).map(|i| (i as u64).wrapping_mul(37).wrapping_add(11)).collect::<Vec<_>>()
            })
            .into_iter()
            .flatten()
            .collect();
            let seq_vec: Vec<u64> = par_ranges_seq(count, |lo, hi| {
                (lo..hi).map(|i| (i as u64).wrapping_mul(37).wrapping_add(11)).collect::<Vec<_>>()
            })
            .into_iter()
            .flatten()
            .collect();
            assert_eq!(par_vec, seq_vec, "flatten mismatch at count={count}");

            let par_sum: u64 = par_ranges(count, |lo, hi| {
                (lo..hi).map(|i| (i as u64).wrapping_mul(13) + 5).sum::<u64>()
            })
            .into_iter()
            .sum();
            let seq_sum: u64 = par_ranges_seq(count, |lo, hi| {
                (lo..hi).map(|i| (i as u64).wrapping_mul(13) + 5).sum::<u64>()
            })
            .into_iter()
            .sum();
            assert_eq!(par_sum, seq_sum, "sum mismatch at count={count}");
        }
    }
}
