#!/usr/bin/env bash
# sBPF v3 release build of one solmath-stark program, with the recipe of the deployed V2
# verifier (platform-tools v1.57, `cargo-build-sbf --arch v3`, profile N: fat LTO, one
# codegen unit, opt-level 2, overflow checks off), in a capped scope.
#
#   build-sbf.sh PROGRAM_DIR OUT_DIR [FEATURES]
#
# PROGRAM_DIR is programs/solmath-stark-verifier, programs/solmath-stark-example-caller or
# programs/aspis-upload (the last is its own workspace with its own Cargo.lock). With DBG=1 the
# build keeps line tables (for the instruction profile) and writes the disassembly.
# Output: OUT_DIR/{*.so,build.log,time,sha,diag,frames} where `frames` lists the stack
# use of the 20 largest frames.
set -euo pipefail
prog=$(realpath "$1"); out=$(realpath -m "$2"); feat=${3:-}
mkdir -p "$out"
export CARGO_PROFILE_RELEASE_LTO=fat CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1 CARGO_PROFILE_RELEASE_OPT_LEVEL=2
export CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false
[ "${DBG:-0}" = 1 ] && export CARGO_PROFILE_RELEASE_DEBUG=line-tables-only
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$out/target}
systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  /usr/bin/time -f "%x %e %M %W" -o "$out/time" \
  cargo-build-sbf --manifest-path "$prog/Cargo.toml" --sbf-out-dir "$out" ${feat:+--features "$feat"} \
    --tools-version v1.57 --arch v3 --offline -j 2 -- --locked >"$out/build.log" 2>&1
so=$(ls "$out"/*.so)
sha256sum "$so" | sed "s|$out/||" >"$out/sha"; stat -c %s "$so" >>"$out/sha"
grep -c "overflows the maximum allowed frame" "$out/build.log" >"$out/diag" || true
llvm=$HOME/.cache/solana/v1.57/platform-tools/llvm/bin
# The unstripped ELF in the target directory carries the function symbols.
full="$CARGO_TARGET_DIR/sbpfv3-solana-solana/release/$(basename "$so")"
"$llvm/llvm-objdump" -d --no-show-raw-insn ${DBG:+-l} "$full" > "$out/dis.txt"
# Stack use per function (frames are 4,096 bytes).
python3 -c '
import re, sys
m, f = {}, None
for l in open(sys.argv[1]):
    h = re.match(r"^[0-9a-f]+ <(.*)>:$", l)
    if h:
        f = h.group(1)
    for x in re.findall(r"\[r10 - 0x([0-9a-f]+)\]", l):
        m[f] = min(m.get(f, 4096), int(x, 16))
# Locals are placed from the bottom of the 4,096-byte frame (r10 - 0x1000) upwards, so a
# function uses 4,096 - k + 8 bytes for its shallowest access [r10 - k].
for f, v in sorted(m.items(), key=lambda t: t[1])[:20]:
    print(4096 - v + 8, f)
' "$out/dis.txt" > "$out/frames"
echo "$(basename "$so") $(cat "$out/time") sha=$(head -1 "$out/sha" | cut -c1-16) bytes=$(tail -1 "$out/sha") diag=$(cat "$out/diag") maxframe=$(head -1 "$out/frames")"
