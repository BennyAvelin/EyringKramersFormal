#!/usr/bin/env bash
set -euo pipefail
GUARDS_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
exec python3 "$GUARDS_DIR/run.py" "$@"
