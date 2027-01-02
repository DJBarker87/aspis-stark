#!/usr/bin/env bash
# Copy the tracked Rust sources of a clone (Cargo.toml, Cargo.lock, crates/, programs/) to
# BUILD_DIR in the layout the committed translation was produced in: the workspace manifest and
# Cargo.lock in BUILD_DIR/aspis-stark-workspace, every member naming that directory in
# `package.workspace`. Rustc then sees crate-relative source paths for the translated crate and
# BUILD_DIR-based paths for its dependencies, so the generated Lean depends on BUILD_DIR only.
#
#   stage.sh REPO BUILD_DIR
set -euo pipefail
repo=$(cd "${1:?repository root}" && pwd); b=${2:?build directory}
ws=aspis-stark-workspace
if [[ -d $b && $(cd "$b" && pwd) == "$repo" ]]; then echo "BUILD_DIR is the repository itself" >&2; exit 2; fi
rm -rf "$b"; mkdir -p "$b"
(cd "$repo" && git ls-files -z Cargo.toml Cargo.lock crates programs | tar --null -T - -cf -) | tar -C "$b" -xf -
cd "$b"
python3 - "$ws" <<'PY'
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
mv Cargo.lock "$ws/Cargo.lock"; rm Cargo.toml
