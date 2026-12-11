#!/usr/bin/env bash
set -euo pipefail

# Run on Linux, as an unprivileged user, in a fresh clone (no .lake directory),
# with the pinned toolchain and bubblewrap installed. Keep the sandbox enabled.
project_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$project_root"
for command_name in lake lean bwrap python3; do
  command -v "$command_name" >/dev/null || { echo "Missing command: $command_name" >&2; exit 2; }
done
if [ "$(id -u)" -eq 0 ]; then
  echo 'Run Comparator verification as an unprivileged user.' >&2
  exit 2
fi
if [ -e .lake ]; then
  echo 'Comparator verification requires a fresh checkout without a .lake directory.' >&2
  exit 2
fi
python3 scripts/check_statement_copy.py
lake comparator --config comparator.json --paranoid
lake build TwoPrimesSquare Challenge Solution
lake env lean scripts/AuditSolution.lean
