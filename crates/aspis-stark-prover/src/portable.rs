//! Target-portable clock and range-parallelism helpers so `aspis-stark-prover`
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

fn split(count: usize, parts: usize) -> (usize, usize) {
    let parts = parts.min(count.max(1)).max(1);
    (parts, (count + parts - 1) / parts)
}

/// Splits `0..count` over the available cores and runs `f(lo, hi)` on each part.
#[cfg(not(target_arch = "wasm32"))]
pub fn par_ranges<R: Send, Fun: Fn(usize, usize) -> R + Sync>(count: usize, f: Fun) -> Vec<R> {
    let threads = std::thread::available_parallelism().map(|v| v.get()).unwrap_or(1).min(16);
    let (parts, chunk) = split(count, threads);
    std::thread::scope(|s| {
        let f = &f;
        let handles: Vec<_> = (0..parts).map(|p| s.spawn(move || f(p * chunk, ((p + 1) * chunk).min(count)))).collect();
        handles.into_iter().map(|h| h.join().expect("worker")).collect()
    })
}

/// Single-threaded wasm32: runs one range `[0, count)` sequentially.
#[cfg(all(target_arch = "wasm32", not(feature = "threads")))]
pub fn par_ranges<R: Send, Fun: Fn(usize, usize) -> R + Sync>(count: usize, f: Fun) -> Vec<R> {
    let (parts, chunk) = split(count, 1);
    (0..parts).map(|p| f(p * chunk, ((p + 1) * chunk).min(count))).collect()
}

/// Threaded wasm32: runs the parts on the rayon thread pool.
#[cfg(all(target_arch = "wasm32", feature = "threads"))]
pub fn par_ranges<R: Send, Fun: Fn(usize, usize) -> R + Sync>(count: usize, f: Fun) -> Vec<R> {
    use rayon::prelude::*;
    let (parts, chunk) = split(count, rayon::current_num_threads().min(16));
    (0..parts).into_par_iter().map(|p| f(p * chunk, ((p + 1) * chunk).min(count))).collect()
}
