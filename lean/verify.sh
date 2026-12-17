#!/usr/bin/env bash
# Build the Lean project, run the axiom audit, and reject `sorry`/custom axioms.
set -euo pipefail
cd "$(dirname "$0")"

echo "== lake build =="
build_output=$(lake build 2>&1)
printf '%s\n' "$build_output"

if printf '%s\n' "$build_output" | grep -q "declaration uses 'sorry'"; then
  echo "FAIL: build reported a 'sorry' declaration" >&2
  exit 1
fi

if grep -rnE '^[[:space:]]*(axiom|constant)[[:space:]]' FunctionFieldBSD FunctionFieldBSD.lean; then
  echo "FAIL: custom axiom/constant declaration found" >&2
  exit 1
fi

echo "== axiom audit =="
audit_output=$(lake env lean Audit.lean 2>&1)
printf '%s\n' "$audit_output"

if printf '%s\n' "$audit_output" | grep -q "sorryAx"; then
  echo "FAIL: sorryAx appears in the axiom audit" >&2
  exit 1
fi

echo "LEAN VERIFICATION PASSED (no sorry, no custom axioms; all audited theorems depend only on Lean/Mathlib axioms)"
