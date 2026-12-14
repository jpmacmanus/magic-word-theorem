#!/usr/bin/env bash
# Run from the project root. Dependencies are pinned in lake-manifest.json.
set -euo pipefail
lake build
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean -DwarningAsError=true EmbeddingCheck.lean | tee "$log"
lake env lean -DwarningAsError=true Referee.lean | tee -a "$log"
# Check the actual axiom reports, including the statement on literal word lists.
python3 - "$log" <<'PY'
from pathlib import Path
import re
import sys

required = {
    "EmbeddingCheck.seventeen",
    "EmbeddingCheck.twenty_six",
    "Referee.theorem_6_2",
    "MagicWord.magicWordTheorem",
    "MagicWord.magicWordDivisibility",
    "MagicWord.cleverWordTheorem",
    "MagicWord.uncannyWordTheorem",
    "MagicWord.Embedding.inclusion_injective",
    "MagicWord.Embedding.inclusion_le",
    "MagicWord.Embedding.padded_embedding",
    "MagicWord.StageI.gamma_iff",
    "MagicWord.Program.correct",
    "MagicWord.Program.expand_algorithm",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
results = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", Path(sys.argv[1]).read_text())
seen = set()
for name, items in results:
    extra = {a.strip() for a in items.split(",")} - allowed
    if extra:
        sys.exit(f"Unexpected axioms for {name}: {extra}")
    seen.add(name)
if required - seen:
    sys.exit(f"Missing axiom reports: {required - seen}")
print(f"Checked {len(seen)} axiom reports.")
PY
lake env lean -DwarningAsError=true Examples.lean
