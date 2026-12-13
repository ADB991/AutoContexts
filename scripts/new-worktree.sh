#!/bin/zsh
# usage: scripts/new-worktree.sh <branch-name>
# Creates .worktrees/<branch-name> on a new branch from origin/main (or main),
# with a copy-on-write clone of .lake so the first build takes seconds.
set -e
name="$1"
[ -z "$name" ] && { echo "usage: $0 <branch-name>"; exit 1; }
root="$(git -C "$(dirname "$0")/.." worktree list --porcelain | head -1 | sed 's/^worktree //')"
git -C "$root" fetch -q origin 2>/dev/null || true
base=main
git -C "$root" rev-parse -q --verify origin/main >/dev/null && base=origin/main
wt="$root/.worktrees/$name"
git -C "$root" worktree add -q -b "$name" "$wt" "$base"
cp -Rcp "$root/.lake" "$wt/.lake"
echo "$wt"
