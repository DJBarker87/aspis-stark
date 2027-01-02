#!/usr/bin/env bash
# Compile StarkGen targets (as check.sh, each compile under timeout 900) and their local import closure one file at a time,
# each in its own capped systemd scope (MemoryHigh=6G, MemoryMax=8G, no swap).
# Run from a build workspace containing src/ (the lean436 sources, the
# vendored ArkLib and CompPoly sources of bchlink/vendor, and src/StarkGen; workspace.sh
# assembles it) and an empty or previously filled lib/. AENEAS_LEAN and
# LEAN_BIN_DIR name the pinned Aeneas Lean backend (0d21a9ec, Mathlib 9d581dff)
# and the Lean 4.36.0-rc2 toolchain; their compiled libraries are only read.
set -euo pipefail
a=${AENEAS_LEAN:?}
export PATH="${LEAN_BIN_DIR:?}:$PATH"
export LEAN_PATH="$PWD/lib:$a/.lake/build/lib/lean"
for pkg in "$a"/.lake/packages/*; do
  LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"
done
mkdir -p logs
if [[ ! -e lakefile.toml ]]; then printf 'name = "starkgen"\n' > lakefile.toml; fi
# Each module is listed with a key: the SHA-256 of its source together with
# the keys of its local imports, so a changed dependency forces a rebuild.
order=$(python3 - "$@" <<'PY'
import hashlib, re, sys, pathlib
src = pathlib.Path('src')
key, out = {}, []
def visit(m):
    if m in key: return key[m]
    p = src / (m.replace('.', '/') + '.lean')
    if not p.exists():                  # Mathlib or other read-only library
        key[m] = ''
        return ''
    text = p.read_bytes()
    deps = []
    # imports may wrap onto the next line (vendored ArkLib)
    for r in re.finditer(r'^(?:public\s+|private\s+)?(?:meta\s+)?import\s+(\S+)',
                         text.decode(), re.M):
        deps.append(visit(r.group(1)))
    h = hashlib.sha256(text + ''.join(deps).encode()).hexdigest()
    key[m] = h
    out.append(m.replace('.', '/') + ' ' + h)
    return h
for t in sys.argv[1:]: visit(t.replace('/', '.'))
print('\n'.join(out))
PY
)
while read -r target key; do
  name=${target//\//.}
  mkdir -p "lib/$(dirname "$target")"
  sha=$(sha256sum "src/$target.lean" | cut -d' ' -f1)
  if [[ -f "lib/$target.olean" && -f "logs/$name.ok" && "$(cat "logs/$name.ok")" == "$key" ]]; then
    continue
  fi
  rm -f "logs/$name.ok"
  flags=()
  if [[ $target == ArkLib/* ]]; then flags=(-DautoImplicit=false); fi   # as bchlink/check.py
  status=0
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -o "logs/$name.time" -f "$target.lean\t%x\t%e\t%M\t%W\t$sha" \
    timeout 900 lake env lean -j1 -M7000 -DElab.async=false "${flags[@]}" -R src -o "lib/$target.olean" "src/$target.lean" \
    > "logs/$name.log" 2>&1 < /dev/null || status=$?
  tail -1 "logs/$name.time" | tee -a runs.tsv
  if ((status)); then
    echo "FAIL $target (status=$status)"
    head -60 "logs/$name.log"
    exit "$status"
  fi
  if grep -Eq 'sorryAx|uses .sorry.|: error:|Lean.ofReduceBool|Lean.trustCompiler' "logs/$name.log"; then
    echo "FAIL $target (sorry, error or native reduction in log)"
    head -60 "logs/$name.log"
    exit 1
  fi
  printf '%s\n' "$key" > "logs/$name.ok"
done <<< "$order"
