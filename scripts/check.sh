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
if grep -rnE 'import Contextuality\.(Scenario|Results)' Contextuality/Math --include='*.lean'; then
  echo "FAIL: Math/ imports a physics/results layer"; fail=1
fi
if grep -rnE 'import Contextuality\.Results' Contextuality/Scenario --include='*.lean'; then
  echo "FAIL: Scenario/ imports Results/"; fail=1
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
  echo "$ax" | grep -vE "propext|Classical.choice|Quot.sound|does not depend on any axioms|depends on axioms" | grep -E "[A-Za-z]" && { echo "FAIL: unexpected axiom or audit error"; fail=1; }
  echo "$ax" | grep -c "depends on axioms\|does not depend" | sed 's/$/ theorems audited/'
fi

[ $fail -eq 0 ] && echo "CHECK PASSED" || { echo "CHECK FAILED"; exit 1; }
