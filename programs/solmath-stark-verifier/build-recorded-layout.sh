#!/usr/bin/env bash
# Reproduce the deployed program binaries: build one program of git revision REV in the
# directory layout the devnet binaries were built in (docs/DEVNET.md, "Build reproducibility").
#
#   build-recorded-layout.sh REV PROGRAM_DIR OUT_DIR [FEATURES]
#
# Run from a clone of this repository. REV is a commit of this repository, PROGRAM_DIR the
# program's directory at that revision (programs/aspis-stark-verifier or
# programs/aspis-stark-example-caller at 108b1ce, whose binaries are the deployed ones).
# The revision is extracted to the fixed path /tmp/aspis-stark-build; the workspace manifest
# and Cargo.lock move to /tmp/aspis-stark-build/aspis-stark-workspace and every member names
# that directory in `package.workspace`, as in the build that produced the deployed binaries.
# Needs solana-cargo-build-sbf 2.3.0 with platform-tools v1.57 on Linux x86_64.
set -euo pipefail
rev=${1:?git revision}; prog=${2:?program directory}; out=$(realpath -m "${3:?output directory}"); feat=${4:-}
B=/tmp/aspis-stark-build
WS=aspis-stark-workspace
rm -rf "$B" "$out"; mkdir -p "$B" "$out"
git archive "$rev" Cargo.toml Cargo.lock crates programs | tar -C "$B" -xf -
cd "$B"
python3 - "$WS" <<'PY'
import re, sys, pathlib
ws = sys.argv[1]
root = pathlib.Path('Cargo.toml').read_text()
members = re.findall(r'"([^"]+)"', re.search(r'members\s*=\s*\[(.*?)\]', root, re.S).group(1))
prof = root[root.index('[profile.release]'):]
pathlib.Path(ws).mkdir()
pathlib.Path(ws, 'Cargo.toml').write_text(
    '[workspace]\nresolver = "2"\nmembers = [\n' + ''.join(f'    "../{m}",\n' for m in members) + ']\n\n' + prof)
for m in members:
    p = pathlib.Path(m, 'Cargo.toml')
    p.write_text(p.read_text().replace('[package]\n', f'[package]\nworkspace = "../../{ws}"\n', 1))
PY
mv Cargo.lock "$WS/Cargo.lock"; rm Cargo.toml
CARGO_PROFILE_RELEASE_LTO=fat \
CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1 \
CARGO_PROFILE_RELEASE_OPT_LEVEL=2 \
CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false \
CARGO_TARGET_DIR="$out/target" \
cargo-build-sbf --manifest-path "$B/$prog/Cargo.toml" ${feat:+--features "$feat"} \
  --sbf-out-dir "$out" --tools-version v1.57 --arch v3 --offline -j 2 -- --locked
sha256sum "$out"/*.so
stat -c '%s %n' "$out"/*.so
