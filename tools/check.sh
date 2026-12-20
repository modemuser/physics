#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

if [ -z "${PYTHON:-}" ] && [ -x .venv/bin/python ]; then PYTHON=.venv/bin/python; fi
PYTHON="${PYTHON:-python3}"

NO_BUILD=0
ALLOW_P0_IMPORTS=0
BRANCH_MODE=0
for arg in "$@"; do
  case "$arg" in
    --no-build) NO_BUILD=1 ;;
    --allow-p0-imports) ALLOW_P0_IMPORTS=1 ;;
    --branch) BRANCH_MODE=1 ;;
  esac
done

echo "== Gate 0: nothing private can be committed =="
for need in "private/" "tools/migrate/" ".lake/" "CLAUDE.local.md"; do
  if ! grep -qxF "$need" .gitignore 2>/dev/null; then
    echo "ERROR: .gitignore does not list $need (restore .gitignore: git checkout -- .gitignore)."
    exit 1
  fi
done
if [ -d .git ]; then
  if [ -n "$(git ls-files -- private tools/migrate CLAUDE.local.md)" ]; then
    echo "ERROR: private/, tools/migrate/ or CLAUDE.local.md is tracked."
    exit 1
  fi
  if [ ! -x .git/hooks/pre-push ]; then
    echo "WARNING: the pre-push hook is not installed: run ./tools/install_hooks.sh"
  fi
fi

echo "== Gate 1: Lean build + no sorry/axiom/native_decide =="
if [ "$NO_BUILD" -eq 0 ]; then
  lake build Physics Laws Reached Mixed TopDown Contrib
  "$PYTHON" tools/check_axioms.py --with-lean
else
  echo "(skipping lake build and #print axioms under --no-build)"
  "$PYTHON" tools/check_axioms.py
fi

echo "== Gate 2: Two-trees import rule =="
if [ "$ALLOW_P0_IMPORTS" -eq 1 ]; then
  "$PYTHON" tools/check_imports.py || echo "(P0 import-rule violations reported; non-fatal under --allow-p0-imports)"
else
  "$PYTHON" tools/check_imports.py
fi

echo "== Gate 3: Registry & spine index checks =="
if [ "$BRANCH_MODE" -eq 1 ]; then
  "$PYTHON" scripts/registry.py check --branch
else
  "$PYTHON" scripts/registry.py check
fi
"$PYTHON" scripts/spine_index.py --check

echo "== Gate 4: Computed records check =="
"$PYTHON" tools/check_computations.py

echo "== Gate 5: Forbidden words & no measured-value comparisons in src/lean/Physics/ =="
"$PYTHON" tools/check_forbidden.py

echo "== Gate 5b: Site navigation (procedure rule 12; when site/ is built) =="
if [ -d site ]; then
  "$PYTHON" tools/check_site_nav.py
  "$PYTHON" tools/test_addresses.py   # addresses hang on keys and ids: a section's /s/<key>.html, a result's id
else
  echo "(site/ not built: tools/build_site.sh first; skipping tools/check_site_nav.py)"
fi

echo "== Gate 6: Module headers, Rests on put-ins, and Records ids =="
"$PYTHON" tools/check_headers.py

echo "== Gate 7: Pyright basic on src/python/physics =="
PYRIGHT=""
if [ -x .venv/bin/pyright ]; then
  PYRIGHT=.venv/bin/pyright
elif [ -x "$(dirname "$PYTHON")/pyright" ]; then
  PYRIGHT="$(dirname "$PYTHON")/pyright"
elif command -v pyright >/dev/null 2>&1; then
  PYRIGHT="$(command -v pyright)"
fi
if [ -z "$PYRIGHT" ]; then
  echo "ERROR: pyright not found (install with: pip install pyright)."
  exit 1
fi
"$PYRIGHT" --pythonpath "$PYTHON" -p pyrightconfig.json

echo "All selected gates completed."
echo "After a commit that changes the package, run: $PYTHON tools/targets_watch.py (procedure rule 18: a REACHED target is seen at once)."
