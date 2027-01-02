#!/usr/bin/env bash
# Reproducible Charon 0.1.315 + Aeneas 0d21a9ec strict extraction (zero overlays)
# for the committed header slice:
#   - air_header -> SolmathStarkAirHeader (crates/solmath-stark-air: air::view_header, format::valid_v2_flags)
#
# Full crate extractions (including ok128 and fits128) live in emit_all_crates.sh.
# Requires: ASPIS_TOOLS_BIN (verified against proofs/v2/starkgen/translate/tools.sha256).
# Usage: bash emit_slices.sh <repo_root> <work_dir> [air_header]
set -euo pipefail
REPO=$(realpath "${1:?repository root}")
WORK=$(realpath -m "${2:?scratch directory}")
shift 2
if [[ $# -eq 0 ]]; then
    set -- air_header
fi

: "${ASPIS_TOOLS_BIN:?}"
mkdir -p "$WORK"
# Pinned tool hashes, and the source tree Charon reads: by default stage.sh copies the clone to
# BUILD_DIR (default /tmp/aspis-stark-build) in the layout the committed translation was made in,
# so the generated files match the committed header slice and the recorded digests byte for byte;
# LAYOUT=repository translates REPO in place with its own Cargo.toml instead.
TOOLS_SHA256=${TOOLS_SHA256:-$REPO/proofs/v2/starkgen/translate/tools.sha256}
if [[ ${LAYOUT:-recorded} == recorded ]]; then
    SRC=${BUILD_DIR:-/tmp/aspis-stark-build}
    bash "$REPO/proofs/v2/starkgen/translate/stage.sh" "$REPO" "$SRC"
    MANIFEST=aspis-stark-workspace/Cargo.toml
else
    SRC=$REPO
    MANIFEST=Cargo.toml
fi

(cd "$ASPIS_TOOLS_BIN" && sha256sum charon charon-driver aeneas) >"$WORK/tools.sha256"
diff -u "$TOOLS_SHA256" "$WORK/tools.sha256"

unset RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER CARGO_ENCODED_RUSTFLAGS CHARON_TOOLCHAIN_IS_IN_PATH
export RUSTUP_TOOLCHAIN=nightly-2026-09-17
export CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=1
export CARGO_PROFILE_RELEASE_CODEGEN_UNITS=2 CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false
export RUSTFLAGS='-Zthreads=1 -C link-arg=-Wl,--threads=1'

scope() {
  local out=$1 label=$2; shift 2
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    timeout --kill-after=10 600 /usr/bin/time -f "$label\t%x\t%e\t%M\t%W" -o "$out/$label.time" "$@" \
    >"$out/$label.log" 2>&1
  cat "$out/$label.time"
}

for target in "$@"; do
  OUT="$WORK/$target"
  rm -rf "$OUT"
  mkdir -p "$OUT/raw"
  echo "aeneas_before: $(pgrep -u "$USER" -x aeneas || echo none)"

  case "$target" in
    air_header)
      NS=SolmathStarkAirHeader
      export CARGO_TARGET_DIR="$WORK/target-air-header"
      cd "$SRC"
      scope "$OUT" charon "$ASPIS_TOOLS_BIN/charon" cargo --preset aeneas --mir built --sysroot default \
        --include core::option::Option --include core::result::Result \
        --start-from "solmath_stark_air::air::view_header" \
        --start-from "solmath_stark_air::format::valid_v2_flags" \
        --dest-file "$OUT/out.llbc" \
        -- --manifest-path "$MANIFEST" \
        -p solmath-stark-air --locked --offline --release --lib --jobs 2
      ;;
    *)
      echo "unknown target: $target" >&2
      exit 2
      ;;
  esac

  cd "$OUT"
  scope "$OUT" aeneas "$ASPIS_TOOLS_BIN/aeneas" -diagnose-translation -sequential -no-progress-bar -abort-on-error \
    -max-recdepth 4096 -backend lean -namespace "$NS" -dest "$OUT/raw" -subdir "$NS" -split-files "$OUT/out.llbc"
  echo "aeneas_after: $(pgrep -u "$USER" -x aeneas || echo none)"
  sha256sum "$OUT/raw/$NS"/*.lean
done
