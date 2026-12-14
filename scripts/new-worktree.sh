#!/bin/zsh
# usage: scripts/new-worktree.sh <branch-name> [base-ref]
# Creates .worktrees/<branch-name> on a new branch from [base-ref] (default: origin/main or main),
# with a copy-on-write clone of .lake so the first build takes seconds.
set -e
name="$1"
base_arg="$2"
[ -z "$name" ] && { echo "usage: $0 <branch-name> [base-ref]"; exit 1; }
root="$(git -C "$(dirname "$0")/.." worktree list --porcelain | head -1 | sed 's/^worktree //')"
if [ -n "$base_arg" ]; then
  base="$base_arg"
else
  git -C "$root" fetch -q origin 2>/dev/null || true
  base=main
  git -C "$root" rev-parse -q --verify origin/main >/dev/null && base=origin/main
fi
wt="$root/.worktrees/$name"
git -C "$root" worktree add -q -b "$name" "$wt" "$base"
lake_src="$root/.lake"
if [ -n "$base_arg" ] && [ -d "$root/.worktrees/$base_arg/.lake" ]; then
  lake_src="$root/.worktrees/$base_arg/.lake"
fi
cp -Rcp "$lake_src" "$wt/.lake"
echo "$wt"
