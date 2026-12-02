#!/bin/sh
# Refresh the bulk sources from a new export, rebuild to check, and print the totals. Usage: scripts/sync_bulk.sh <export.jsonl>
set -e
cd "$(dirname "$0")/.."
python3 scripts/import_bulk.py "$1"
(cd site && node build.mjs)
