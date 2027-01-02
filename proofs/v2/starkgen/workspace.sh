#!/usr/bin/env bash
# Assemble the build workspace that check.sh and bytecode-check.sh compile from.
#
#   workspace.sh ASPISZK_CHECKOUT WORK_DIR
#
# ASPISZK_CHECKOUT is a git checkout of https://github.com/DJBarker87/aspisZK whose
# proofs/v2/lean436 and proofs/v2/bchlink/vendor trees are the pinned ones (git tree ids
# checked below; main at 3a0cde9497b has them). WORK_DIR/src receives, as in REPLAY-PIN.md:
# proofs/v2/lean436 without its Priv/ directories, Priv/P10/Secret.lean as src/P10/Secret.lean, the vendored
# ArkLib and CompPoly sources, StarkGen/ and translate/SolmathStarkAirHeader/ of this
# repository; WORK_DIR/lib starts empty. Some modules read files relative to the working
# directory: Differential.lean reads payment.v1 (both payment vectors are copied to WORK_DIR),
# FitsVectors.lean reads fits-input.txt (written by fits128_ref.py --lean), and TestCases.lean
# and FixtureHints.lean read StarkGen/FiatShamir/Discharge/fixtures/ (copied to WORK_DIR).
# Then, in WORK_DIR:
#   AENEAS_LEAN=... LEAN_BIN_DIR=... bash bytecode-check.sh <module> ...
set -euo pipefail
zk=$(cd "${1:?aspisZK checkout}" && pwd); work=${2:?work directory}
mkdir -p "$(dirname "$work")"; work=$(cd "$(dirname "$work")" && pwd)/$(basename "$work")
here=$(cd "$(dirname "$0")" && pwd)
want_lean436=daf10d638d4d2dc86743ebbbbb46b4a8449000f8
want_vendor=827eef3f959513f1a48c74cac49aaf4259699e26
got_lean436=$(git -C "$zk" rev-parse HEAD:proofs/v2/lean436)
got_vendor=$(git -C "$zk" rev-parse HEAD:proofs/v2/bchlink/vendor)
[[ $got_lean436 == "$want_lean436" && $got_vendor == "$want_vendor" ]] || {
  echo "unexpected proofs/v2/lean436 ($got_lean436) or bchlink/vendor ($got_vendor) tree" >&2; exit 1; }
[[ -z $(git -C "$zk" status --porcelain -- proofs/v2/lean436 proofs/v2/bchlink/vendor) ]] || {
  echo "local changes under proofs/v2/lean436 or proofs/v2/bchlink/vendor" >&2; exit 1; }
[[ ! -e $work/src && ! -e $work/lib ]] || { echo "$work/src or $work/lib exists" >&2; exit 1; }
mkdir -p "$work/src/P10" "$work/lib"
(cd "$zk/proofs/v2/lean436" && find . -name Priv -prune -o -name '*.lean' -print0 | cpio -0pdm --quiet "$work/src")
cp "$zk/proofs/v2/lean436/Priv/P10/Secret.lean" "$work/src/P10/Secret.lean"
for d in ArkLib CompPoly; do
  (cd "$zk/proofs/v2/bchlink/vendor" && find "$d" -name '*.lean' -print0 | cpio -0pdm --quiet "$work/src")
done
(cd "$here" && find StarkGen -name '*.lean' -print0 | cpio -0pdm --quiet "$work/src")
(cd "$here/translate" && find SolmathStarkAirHeader -name '*.lean' -print0 | cpio -0pdm --quiet "$work/src")
cp "$here/bytecode-check.sh" "$here/check.sh" "$work/"
cp "$here/StarkGen/Bytecode/vectors/payment.v1" "$here/StarkGen/Bytecode/vectors/payment.v2" "$work/"
mkdir -p "$work/StarkGen/FiatShamir/Discharge"
cp -R "$here/StarkGen/FiatShamir/Discharge/fixtures" "$work/StarkGen/FiatShamir/Discharge/"
python3 -B "$here/StarkGen/FiatShamir/Discharge/fits128_ref.py" --lean "$work/fits-input.txt" >/dev/null
echo "$(find "$work/src" -name '*.lean' | wc -l) Lean files in $work/src"
