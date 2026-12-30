#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

echo "=== Toolchain ==="
lean --version
lake --version

echo "=== Static forbidden-token scan ==="
if grep -rnE '\b(sorry|admit|native_decide|axiom)\b' ProPAnabelian ProPAnabelian.lean Audit.lean; then
  echo "ERROR: forbidden token found!"
  exit 1
fi
echo "OK: zero sorry / admit / native_decide / axiom."

echo "=== Fetching Mathlib cache (if available) ==="
lake exe cache get || true

echo "=== Building ProPAnabelian and Audit ==="
lake build ProPAnabelian Audit
lake env lean -DwarningAsError=true Audit.lean
echo "=== REPLAY_SUCCESS ==="
