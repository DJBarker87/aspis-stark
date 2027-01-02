#!/usr/bin/env bash
# Reproducible Charon 0.1.315 + Aeneas 0d21a9ec strict extraction recipe for
# all three solmath-stark crates (zero overlays, zero sorries, -abort-on-error):
#   - stark       -> SolmathStark           (crates/solmath-stark verifier core + ok128)
#   - air         -> SolmathStarkAir        (crates/solmath-stark-air default features)
#   - air_builder -> SolmathStarkAirBuilder (crates/solmath-stark-air --features builder: builder::decode)
#   - prover      -> SolmathStarkProver     (crates/solmath-stark-prover --features serial: proving core + aux)
#
# Requires: ASPIS_TOOLS_BIN (verified against proofs/v2/starkgen/translate/tools.sha256).
# Usage: bash emit_all_crates.sh <repo_root> <work_dir> [stark air air_builder prover]
set -euo pipefail

REPO=$(realpath "${1:?repository root}")
WORK=$(realpath -m "${2:?scratch directory}")
shift 2
if [[ $# -eq 0 ]]; then
    set -- stark air air_builder prover
fi

: "${ASPIS_TOOLS_BIN:?set ASPIS_TOOLS_BIN to the pinned charon/aeneas bin directory}"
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
export CARGO_NET_OFFLINE=true
export CARGO_BUILD_JOBS=2
export RAYON_NUM_THREADS=1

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
    echo "=== target: $target ==="
    echo "aeneas_before: $(pgrep -u "$USER" -x aeneas || echo none)"

    cd "$SRC"
    case "$target" in
        stark)
            NS=SolmathStark
            export CARGO_TARGET_DIR="$WORK/target-charon-stark"
            scope "$OUT" charon "$ASPIS_TOOLS_BIN/charon" cargo \
                --preset aeneas --mir built --sysroot default \
                --include core::option::Option --include core::result::Result \
                --start-from "solmath_stark::verify::verify_flat" \
                --start-from "solmath_stark::ok128::ok128_ok" \
                --start-from "solmath_stark::ok128::derive" \
                --start-from "solmath_stark::ok128::atom_numerator_ok" \
                --start-from "solmath_stark::ok128::bits" \
                --start-from "solmath_stark::config::ConfigMeta::encode_into" \
                --start-from "solmath_stark::config::config_meta_ok128" \
                --start-from "solmath_stark::masking::AirWeights" \
                --start-from "solmath_stark::masking::below" \
                --start-from "solmath_stark::evaluator::NoZk" \
                --dest-file "$OUT/out.llbc" \
                -- --manifest-path "$MANIFEST" \
                -p solmath-stark --lib --offline --locked --jobs 2
            ;;
        air)
            NS=SolmathStarkAir
            export CARGO_TARGET_DIR="$WORK/target-charon-air"
            scope "$OUT" charon "$ASPIS_TOOLS_BIN/charon" cargo \
                --preset aeneas --mir built --sysroot default \
                --include core::option::Option --include core::result::Result \
                --exclude "solmath_stark_air::validate::{core::fmt::Debug<solmath_stark_air::validate::Located>}" \
                --exclude "solmath_stark_air::interface::evaluate_pieces" \
                --dest-file "$OUT/out.llbc" \
                -- --manifest-path "$MANIFEST" \
                -p solmath-stark-air --lib --offline --locked --jobs 2
            ;;
        air_builder)
            NS=SolmathStarkAirBuilder
            export CARGO_TARGET_DIR="$WORK/target-charon-air-builder"
            scope "$OUT" charon "$ASPIS_TOOLS_BIN/charon" cargo \
                --preset aeneas --mir built --sysroot default \
                --include core::option::Option --include core::result::Result \
                --start-from "solmath_stark_air::builder::decode" \
                --dest-file "$OUT/out.llbc" \
                -- --manifest-path "$MANIFEST" \
                -p solmath-stark-air --features builder --lib --offline --locked --jobs 2
            ;;
        prover)
            NS=SolmathStarkProver
            export CARGO_TARGET_DIR="$WORK/target-charon-prover"
            scope "$OUT" charon "$ASPIS_TOOLS_BIN/charon" cargo \
                --preset aeneas --mir built --sysroot default \
                --include core::option::Option --include core::result::Result \
                --start-from "solmath_stark_prover::air::prove_air_seeded" \
                --start-from "solmath_stark_prover::air::prove_air_config_seeded" \
                --start-from "solmath_stark_prover::air::try_prove_air_fresh_typed" \
                --start-from "solmath_stark_prover::air::check_rows" \
                --start-from "solmath_stark_prover::air::build_helpers" \
                --start-from "solmath_stark_prover::air::try_build_helpers" \
                --start-from "solmath_stark_prover::prove::prove_typed" \
                --start-from "solmath_stark_prover::prove::prove_retrying" \
                --start-from "solmath_stark_prover::portable::par_ranges_seq" \
                --start-from "solmath_stark_prover::trace::TraceFile::decode" \
                --start-from "solmath_stark_prover::poseidon24::Params::plonky3" \
                --start-from "solmath_stark_prover::poseidon24::permute_block" \
                --start-from "solmath_stark_prover::hash::Sha256" \
                --dest-file "$OUT/out.llbc" \
                -- --manifest-path "$MANIFEST" \
                -p solmath-stark-prover --features serial --lib --offline --locked --jobs 2
            ;;
        *)
            echo "unknown target: $target" >&2
            exit 2
            ;;
    esac

    cd "$OUT"
    scope "$OUT" aeneas "$ASPIS_TOOLS_BIN/aeneas" \
        -diagnose-translation -sequential -no-progress-bar -abort-on-error \
        -max-recdepth 4096 -backend lean -namespace "$NS" \
        -dest "$OUT/raw" -subdir "$NS" -split-files "$OUT/out.llbc"

    echo "aeneas_after: $(pgrep -u "$USER" -x aeneas || echo none)"

    FUNS="$OUT/raw/$NS/Funs.lean"
    TOTAL_DEFS=$(grep -cE '^(def|partial def) ' "$FUNS" || true)
    LOOP_DEFS=$(grep -cE '^(def|partial def) .*_loop' "$FUNS" || true)
    NONLOOP_DEFS=$((TOTAL_DEFS - LOOP_DEFS))
    SORRY_COUNT=$(grep -c '\bsorry\b' "$FUNS" || true)
    EXT_AXIOMS=$(grep -c '^axiom ' "$OUT/raw/$NS/FunsExternal_Template.lean" 2>/dev/null || echo 0)
    echo "stats	$target	total_defs=$TOTAL_DEFS	nonloop=$NONLOOP_DEFS	loops=$LOOP_DEFS	sorries=$SORRY_COUNT	ext_axioms=$EXT_AXIOMS"
    (cd "$OUT/raw" && sha256sum "$NS"/*.lean)
done
