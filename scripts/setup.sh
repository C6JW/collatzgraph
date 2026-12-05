#!/usr/bin/env bash
# One-time setup: Lean (through elan), the prebuilt Mathlib, and a first build of this project.
# Installs elan under ~/.elan if it is missing; everything else stays inside this folder.
# Needs about 8 GB of disk. Usage: bash scripts/setup.sh [--no-build]
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
if ! command -v lake >/dev/null 2>&1; then
  echo "Installing elan (the Lean version manager) into ~/.elan"
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
fi
echo "Fetching the prebuilt Mathlib (a few GB the first time)"
lake exe cache get
if [ "${1:-}" != "--no-build" ]; then
  echo "Building the problems and the proofs accepted so far"
  lake build 2>&1 | grep -v "module system" | tail -3
fi
echo "Ready. Next: python3 tools/cg.py list"
