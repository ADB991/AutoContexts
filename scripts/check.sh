#!/bin/zsh
# Run from the root of a checkout or worktree. Exits non-zero if the tree is not mergeable.
set -e
cd "$(git rev-parse --show-toplevel)"
fail=0

echo "== forbidden constructs"
if grep -rnE '(^|[^[:alnum:]_.])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(private |protected )?axiom |^[[:space:]]*unsafe |implemented_by|@\[extern' Contextuality --include='*.lean'; then
  echo "FAIL: forbidden construct found"; fail=1
fi

echo "== layers"
if grep -rnE 'import Contextuality\.(Scenario|Problem[0-9]+|Results)' Contextuality/Math --include='*.lean'; then
  echo "FAIL: Math/ imports a physics/problem layer"; fail=1
fi
if grep -rnE 'import Contextuality\.(Problem[0-9]+|Results)' Contextuality/Scenario --include='*.lean'; then
  echo "FAIL: Scenario/ imports a problem layer"; fail=1
fi
if [ -d Contextuality/Problem36 ] && grep -rnE 'import Contextuality\.Problem43' Contextuality/Problem36 --include='*.lean'; then
  echo "FAIL: Problem36/ imports Problem43/"; fail=1
fi
if [ -d Contextuality/Problem43 ] && grep -rnE 'import Contextuality\.Problem36' Contextuality/Problem43 --include='*.lean'; then
  echo "FAIL: Problem43/ imports Problem36/"; fail=1
fi

echo "== every file is imported by Contextuality.lean"
for f in $(find Contextuality -name '*.lean' | sort); do
  m="$(echo "${f%.lean}" | tr / .)"
  grep -q "import $m\$" Contextuality.lean || { echo "FAIL: $m is not imported in Contextuality.lean"; fail=1; }
done

echo "== build"
out="$(lake build 2>&1)" || { echo "$out" | tail -40; echo "FAIL: build"; exit 1; }
echo "$out" | grep -E "declaration uses 'sorry'|^error" && { echo "FAIL: sorry or error in build output"; fail=1; }
echo "$out" | tail -1

if [ -f scripts/Audit.lean ]; then
  echo "== axioms"
  ax="$(lake env lean scripts/Audit.lean 2>&1)"
  bad="$(echo "$ax" | tr '\n' ' ' | grep -oE "depends on axioms: \[[^]]*\]" | sed -E 's/.*\[(.*)\]/\1/' | tr ',' '\n' | tr -d ' ' | grep -v '^$' | grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)"
  junk="$(echo "$ax" | tr '\n' ' ' | sed -E "s/'[^']*' (depends on axioms: \[[^]]*\]|does not depend on any axioms)//g" | tr -d ' ')"
  [ -n "$bad" ] && { echo "FAIL: non-standard axioms: $bad"; fail=1; }
  [ -n "$junk" ] && { echo "FAIL: unexpected audit output: ${junk:0:200}"; fail=1; }
  echo "$ax" | grep -c "depends on axioms\|does not depend" | sed 's/$/ theorems audited/'
fi

[ $fail -eq 0 ] && echo "CHECK PASSED" || { echo "CHECK FAILED"; exit 1; }
