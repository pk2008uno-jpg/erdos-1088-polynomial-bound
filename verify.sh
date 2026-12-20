#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "$0")"
for program in bwrap lake lean python3; do
    command -v "$program" >/dev/null || {
        printf 'Missing required program: %s\n' "$program" >&2
        exit 1
    }
done

prefix=$(lean --print-prefix)
for binary in nanoda_bin con-ron; do
    test -x "$prefix/bin/$binary" || {
        printf 'The pinned Lean toolchain is missing %s.\n' "$binary" >&2
        exit 1
    }
done

local_config=$(mktemp)
trap 'rm -f -- "$local_config"' EXIT

python3 - comparator.json "$local_config" "$prefix" <<'PYCONF'
import json
from pathlib import Path
import sys

original, output, toolchain = map(Path, sys.argv[1:])
config = json.loads(original.read_text(encoding="utf-8"))
if "external_kernels" in config:
    raise SystemExit("The registry configuration must omit external_kernels.")
config["external_kernels"] = {
    "nanoda": [str(toolchain / "bin" / "nanoda_bin")],
    "con-ron": [str(toolchain / "bin" / "con-ron")],
}
output.write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
PYCONF

lake exe cache get Challenge.lean Solution.lean
lake build Challenge Solution
lake comparator --config "$local_config"
