#!/bin/sh
# check_axioms.sh: print the axioms of every theorem of the package and check them.
#
# Run it inside the package folder AFTER `lake build` (see README.md).  It runs
#     lake env lean check_axioms.lean
# and then checks that
#   (1) exactly 207 theorems are reported,
#   (2) every axiom list is a subset of  propext, Classical.choice, Quot.sound,
#   (3) the output contains no `sorry` warning and no error.
# Exit status 0 = all three hold; 1 = otherwise.  Nothing is written to disk.
set -u
EXPECTED=207
out=$(lake env lean check_axioms.lean 2>&1)
rc=$?
printf '%s\n' "$out"
echo "----"
if [ "$rc" -ne 0 ]; then
  echo "FAIL: lean exited with status $rc"
  exit 1
fi
n_dep=$(printf '%s\n' "$out" | grep -c "depends on axioms")
n_none=$(printf '%s\n' "$out" | grep -c "does not depend on any axioms")
n=$((n_dep + n_none))
bad=$(printf '%s\n' "$out" | grep "depends on axioms" | sed 's/.*depends on axioms: \[//; s/\].*//' | tr ',' '\n' | sed 's/^ *//; s/ *$//' | grep -v -x -e propext -e Classical.choice -e Quot.sound -e '')
sorries=$(printf '%s\n' "$out" | grep -c -i -e "sorry" -e "error")
status=0
if [ "$n" -ne "$EXPECTED" ]; then
  echo "FAIL: $n theorems reported, expected $EXPECTED"
  status=1
fi
if [ -n "$bad" ]; then
  echo "FAIL: axioms outside the standard three:"
  printf '%s\n' "$bad" | sort -u
  status=1
fi
if [ "$sorries" -ne 0 ]; then
  echo "FAIL: the output mentions sorry or error ($sorries lines)"
  status=1
fi
if [ "$status" -eq 0 ]; then
  echo "OK: $n theorems, axioms within {propext, Classical.choice, Quot.sound}, no sorry"
fi
exit $status
