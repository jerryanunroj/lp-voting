#!/bin/sh
# Run in a project with dependencies installed, e.g. after lake exe cache get.
set -efu
cd "$(dirname "$0")"
case "${1:-}" in
  ""|--external) ;;
  *) echo "Usage: $0 [--external]" >&2; exit 2 ;;
esac
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-6}"
lake build Voting
lake env lean -DautoImplicit=false Audit.lean
lake env leanchecker --fresh -v Voting
if [ "${1:-}" = "--external" ]; then
  # Audit.lean writes all safe project declarations, including private ones.
  set -- $(cat .lake/replay/roots.txt)
  [ "$#" -gt 0 ] || exit 1
  echo "Exporting $# project declarations and their dependencies"
  lake env leanexport Voting -- "$@" > .lake/replay/proof.ndjson
  echo "Checking the export with leanchecker-paranoid"
  lake env leanchecker-paranoid --from-export .lake/replay/proof.ndjson
  echo "Checking the export with Lean4Lean"
  lake env lean4lean --import .lake/replay/proof.ndjson
  echo "Checking the export with Nanoda"
  lake env nanoda_bin nanoda.json
fi
