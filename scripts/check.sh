#!/bin/zsh
# Run from the root of a checkout or worktree. Exits non-zero if the tree is not mergeable.
set -e
cd "$(git rev-parse --show-toplevel)"
fail=0

echo "== forbidden constructs"
if grep -rnE '(^|[^[:alnum:]_.])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(private |protected )?axiom |^[[:space:]]*unsafe |implemented_by|@\[extern|debug\.skipKernelTC' Contextuality --include='*.lean'; then
  echo "FAIL: forbidden construct found"; fail=1
fi

echo "== layers"
extract_imports() {
  grep -rnE '^[[:space:]]*(public[[:space:]]+)?import[[:space:]]+' "$1" --include='*.lean' \
    | sed -E 's/^([^:]+:[0-9]+):[[:space:]]*(public[[:space:]]+)?import[[:space:]]+/\1 /' \
    | while read -r loc rest; do
        for mod in ${=rest}; do
          echo "$loc $mod"
        done
      done
}
if extract_imports Contextuality | grep -E ' Contextuality$'; then
  echo "FAIL: submodule imports root module Contextuality"; fail=1
fi
if extract_imports Contextuality/Math | grep -E ' Contextuality\.(Scenario|Problem[0-9]+|Results)(\.|$)'; then
  echo "FAIL: Math/ imports a physics/problem layer"; fail=1
fi
if extract_imports Contextuality/Scenario | grep -E ' Contextuality\.(Problem[0-9]+|Results)(\.|$)'; then
  echo "FAIL: Scenario/ imports a problem layer"; fail=1
fi
for d in Contextuality/Problem*; do
  [ -d "$d" ] || continue
  pname="$(basename "$d")"
  bad_imp="$(extract_imports "$d" | grep -E ' Contextuality\.Problem[0-9]+(\.|$)' | grep -vE " Contextuality\.${pname}(\.|$)" || true)"
  if [ -n "$bad_imp" ]; then
    echo "$bad_imp"
    echo "FAIL: $pname imports another Problem directory"; fail=1
  fi
done

echo "== every file is imported by Contextuality.lean"
for f in $(find Contextuality -name '*.lean' | sort); do
  m="$(echo "${f%.lean}" | tr / .)"
  grep -q "import $m\$" Contextuality.lean || { echo "FAIL: $m is not imported in Contextuality.lean"; fail=1; }
done

echo "== build"
out="$(lake build 2>&1)" || { echo "$out" | tail -40; echo "FAIL: build"; exit 1; }
echo "$out" | grep -E "declaration uses 'sorry'|^error:|warning:" && { echo "FAIL: sorry, error, or warning in build output"; fail=1; }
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
