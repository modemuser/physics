#!/usr/bin/env bash
# Download the finished Lean build of a release, so that a fresh clone does not compile for hours.
#
#   tools/get-build.sh            the newest release tag reachable from your checkout
#   tools/get-build.sh v0.1       a given release
#
# It unpacks into .lake/build, then fetches Mathlib's own prebuilt files (lake exe cache get).
# Afterwards `lake build` checks every file's trace against the source and rebuilds only what
# no longer matches: everything you changed since the release, and whatever imports it.
# Needs: git, curl, tar, and either sha256sum or shasum. Run it from the repository's root.
set -euo pipefail

REPO="${PHYSICS_REPO:-modemuser/physics}"
cd "$(git rev-parse --show-toplevel)"
v="${1:-$(git describe --tags --abbrev=0 --match 'v*' 2>/dev/null || true)}"
if [ -z "$v" ]; then echo "No release tag found; give one, e.g. tools/get-build.sh v0.1" >&2; exit 1; fi
base="https://github.com/$REPO/releases/download/$v"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT

echo "Release $v of $REPO"
curl -fsSL "$base/lean-build-$v.txt" -o "$tmp/info.txt" || { echo "This release has no Lean build attached." >&2; exit 1; }
cat "$tmp/info.txt"
want="$(sed -n 's/^toolchain=//p' "$tmp/info.txt")"
if [ "$want" != "$(cat lean-toolchain)" ]; then
  echo "The release was built with $want, your checkout asks for $(cat lean-toolchain): the download would not be used." >&2; exit 1
fi
curl -fsSL "$base/lean-build-$v.sha256" -o "$tmp/sums"
n="$(sed -n 's/^parts=//p' "$tmp/info.txt")"
for ((i = 0; i < n; i++)); do
  part="lean-build-$v.tar.gz.part$(printf '%02d' "$i")"
  echo "== $part"
  curl -fL --progress-bar "$base/$part" -o "$tmp/$part"
done
( cd "$tmp" && if command -v sha256sum >/dev/null; then sha256sum -c sums; else shasum -a 256 -c sums; fi )
mkdir -p .lake
cat "$tmp"/lean-build-"$v".tar.gz.part* | tar -xzf - -C .
echo "== Mathlib, prebuilt"
lake exe cache get
echo
echo "Done. 'lake build' now rebuilds only what differs from $v."
if [ "$(git rev-list -n1 "$v")" != "$(git rev-parse HEAD)" ]; then
  echo "Your checkout is $(git rev-list --count "$v"..HEAD) commits past $v: the Lean files changed since then are rebuilt, with what imports them."
fi
