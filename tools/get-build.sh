#!/usr/bin/env bash
# Fetch what can be fetched prebuilt, so that a fresh clone compiles as little as possible.
#
#   tools/get-build.sh            the newest release tag reachable from your checkout
#   tools/get-build.sh v0.1       a given release
#
# Always: Mathlib's own prebuilt files (lake exe cache get). Then, if the release has our finished
# Lean build attached and it was made with your toolchain, it is unpacked into .lake/build. If not
# (no release yet, none attached, another toolchain, a failed download), nothing is lost: the
# script says so and `lake build` compiles our files itself (the trunk Physics.E8.Basic takes about
# half an hour once). Either way `lake build` checks every file's trace against the source and
# rebuilds only what no longer matches.
# Needs: git, curl, tar, and either sha256sum or shasum. Run it from the repository's root.
set -euo pipefail

REPO="${PHYSICS_REPO:-modemuser/physics}"
cd "$(git rev-parse --show-toplevel)"

echo "== Mathlib, prebuilt"
lake exe cache get

fallback() {
  echo
  echo "$1"
  echo "Nothing is lost: 'lake build' compiles our files itself. The trunk Physics.E8.Basic takes about half an"
  echo "hour and 11 GB of memory once; every file after it a minute or so."
  exit 0
}

v="${1:-$(git describe --tags --abbrev=0 --match 'v*' 2>/dev/null || true)}"
[ -n "$v" ] || fallback "No release tag in your checkout, so there is no prebuilt build of ours to fetch."
base="https://github.com/$REPO/releases/download/$v"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT

echo "== Our build, from release $v of $REPO"
curl -fsSL "$base/lean-build-$v.txt" -o "$tmp/info.txt" 2>/dev/null || fallback "Release $v has no Lean build attached (yet)."
cat "$tmp/info.txt"
want="$(sed -n 's/^toolchain=//p' "$tmp/info.txt")"
[ "$want" = "$(cat lean-toolchain)" ] || fallback "Release $v was built with $want, your checkout asks for $(cat lean-toolchain): its build would not be used."
curl -fsSL "$base/lean-build-$v.sha256" -o "$tmp/sums" || fallback "The checksums of release $v could not be downloaded."
n="$(sed -n 's/^parts=//p' "$tmp/info.txt")"
for ((i = 0; i < n; i++)); do
  part="lean-build-$v.tar.gz.part$(printf '%02d' "$i")"
  echo "== $part"
  curl -fL --progress-bar "$base/$part" -o "$tmp/$part" || fallback "The download of $part failed."
done
( cd "$tmp" && if command -v sha256sum >/dev/null; then sha256sum -c --quiet sums; else shasum -a 256 -c --quiet sums; fi ) \
  || fallback "The download of release $v's build did not match its checksums; it was not used."
mkdir -p .lake
cat "$tmp"/lean-build-"$v".tar.gz.part* | tar -xzf - -C .
echo
echo "Done. 'lake build' now rebuilds only what differs from $v."
if [ "$(git rev-list -n1 "$v")" != "$(git rev-parse HEAD)" ]; then
  echo "Your checkout is $(git rev-list --count "$v"..HEAD) commits past $v: the Lean files changed since then are rebuilt, with what imports them."
fi
