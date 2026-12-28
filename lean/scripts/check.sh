#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# Verify the pinned sources, the proved declarations and the statement comparison.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
(cd .. && sha256sum --check --quiet lean/FROZEN_STATEMENTS_SHA256SUMS)
if [[ ${1:-} == --test ]]; then
    printf '%s\n' 'Source checksums verified.'
    exit 0
fi
if [[ ! -s .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    if [[ -L .lake/packages || -L .lake/packages/mathlib ]]; then
        echo "The linked package tree has no prebuilt Mathlib." >&2
        exit 1
    fi
    lake exe cache get
fi
lake --no-cache build Spin RegistrySolution
lake env lean PrintAxioms.lean
lake --no-cache comparator --config=comparator.json
