#!/bin/sh
# Lean 4.8.0, no downloaded libraries or existing object files required.
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d "${TMPDIR:-/tmp}/modal-check.XXXXXXXX")
cleanup() {
    rm -f "$work/"*.olean "$work/report"
    rmdir "$work"
}
trap cleanup EXIT
export LEAN_PATH="$work"
lean --version
while read -r unit; do
    printf '\nChecking %s\n' "$unit.lean"
    lean --trust=0 "$unit.lean" -o "$work/$unit.olean" > "$work/report" 2>&1 ||
      { cat "$work/report"; exit 1; }
    cat "$work/report"
    if grep -Eq 'sorryAx|warning:|error:|PANIC' "$work/report"; then exit 1; fi
done < modules.txt
lean --trust=0 -DwarningAsError=true Claim.lean
