#!/usr/bin/env bash
# Install the repository's git hooks: .git/hooks/pre-push runs tools/hooks/pre-push (the tracked-path check and
# the forbidden-word scan) before every push. Run once after cloning or after `git init`: ./tools/install_hooks.sh
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
if [ ! -d .git ]; then echo "No .git here: run this after git init or clone." >&2; exit 1; fi
mkdir -p .git/hooks
cat > .git/hooks/pre-push <<'EOF'
#!/usr/bin/env bash
exec "$(git rev-parse --show-toplevel)/tools/hooks/pre-push" "$@"
EOF
chmod +x .git/hooks/pre-push tools/hooks/pre-push
echo "Installed .git/hooks/pre-push -> tools/hooks/pre-push"
