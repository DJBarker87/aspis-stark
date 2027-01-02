#!/usr/bin/env bash
# Builds the WebAssembly module and its wasm-bindgen glue.
#
#   build.sh [OUT_DIR]          single-threaded (default), targets web and nodejs
#   THREADS=1 build.sh OUT_DIR  wasm threads (nightly, atomics, shared memory)
#
# Needs the wasm32-unknown-unknown target and wasm-bindgen-cli 0.2.130 on PATH.
# SIMD128 is enabled (every current browser engine and Node 16.4+ support it).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
out=${1:-$here/pkg}
mkdir -p "$out"
remap="--remap-path-prefix=$HOME=BUILD_HOME --remap-path-prefix=$repo=/solmath-stark"
if [ "${THREADS:-0}" = 1 ]; then
  export RUSTFLAGS="$remap -C target-feature=+atomics,+bulk-memory,+mutable-globals,+simd128 -C link-arg=--shared-memory -C link-arg=--max-memory=4294967296 -C link-arg=--import-memory -C link-arg=--export=__wasm_init_tls -C link-arg=--export=__tls_size -C link-arg=--export=__tls_align -C link-arg=--export=__tls_base"
  tdir=${CARGO_TARGET_DIR:-$here/target-threads}
  timeout 1800 cargo +${NIGHTLY:-nightly} build --manifest-path "$here/Cargo.toml" --target-dir "$tdir" --release --target wasm32-unknown-unknown \
    --features threads -Z build-std=panic_abort,std -j "${JOBS:-2}"
  wasm=$tdir/wasm32-unknown-unknown/release/solmath_stark_wasm.wasm
  wasm-bindgen --target web --out-dir "$out/web-threads" "$wasm"
else
  export RUSTFLAGS="$remap -C target-feature=+simd128,+bulk-memory"
  tdir=${CARGO_TARGET_DIR:-$here/target}
  timeout 1800 cargo build --manifest-path "$here/Cargo.toml" --target-dir "$tdir" --release --target wasm32-unknown-unknown -j "${JOBS:-2}"
  wasm=$tdir/wasm32-unknown-unknown/release/solmath_stark_wasm.wasm
  wasm-bindgen --target web --out-dir "$out/web" "$wasm"
  wasm-bindgen --target nodejs --out-dir "$out/node" "$wasm"
fi
for f in "$out"/*/solmath_stark_wasm_bg.wasm; do
  leaks=$(strings "$f" | grep -cE "/Users/|/home/|$(whoami)" || true)
  if [ "$leaks" -ne 0 ]; then
    echo "ERROR: $f contains $leaks local path string(s)" >&2
    exit 1
  fi
  printf '%s raw %s gzip %s leaks %s\n' "$f" "$(wc -c <"$f" | tr -d ' ')" "$(gzip -9c "$f" | wc -c | tr -d ' ')" "$leaks"
done
