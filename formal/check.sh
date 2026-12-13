#!/usr/bin/env bash
# Clean standalone build. No Lake cache, network access or external Lean libraries.
set -euo pipefail
cd "$(dirname "$0")"
bin="$(lean --print-prefix)/bin"
version="$("$bin/lean" --version)"
[[ "$(cat lean-toolchain)" == v4.33.1 && "$version" == "Lean (version 4.33.1,"* ]] ||
  { echo "Expected Lean 4.33.1, got $version" >&2; exit 1; }
echo "$version"
work="$(mktemp -d "${TMPDIR:-/tmp}/TLCA-8-replay.XXXXXXXX")"
trap 'rm -rf "$work"' EXIT
mkdir "$work/FrontierResearch"
cp FrontierResearch/*.lean "$work/FrontierResearch/"
cp FrontierResearch.lean AxiomAudit.lean audit.json "$work/"
cd "$work"
export LEAN_PATH="$PWD"
modules=(
  FrontierResearch/{Beta,Residual,Triangle,Cofinal,Strategy,Controls,Boxes,Diagonal}
  FrontierResearch/{TreeSyntax,Chains,Enumeration,RedirectCore,Joining,Closed,Strengthening}
  FrontierResearch/{Numerals,RecursiveCode,RecursiveTerms,RecursiveCompiler,RecursiveControls,Bounds,Encoding,TreeCode}
  FrontierResearch/{Effective,Compute,ListCode,Below,Binder,SyntaxCode}
  FrontierResearch/{CoverCode,PathCode,CofinalCode,ChainCode,Positive}
  FrontierResearch/MeetingTime
  FrontierResearch/Seed
  FrontierResearch AxiomAudit
)
for mod in "${modules[@]}"; do
  "$bin/lean" -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee "$mod.log"
done
python3 - <<'PY'
from pathlib import Path
import json
rows = json.loads(Path('audit.json').read_text())['declarations']
lines = Path('AxiomAudit.log').read_text().splitlines()
expected = []
for row in rows:
    axioms = row['allowed_axioms']
    if not set(axioms) <= {'propext', 'Quot.sound', 'Classical.choice'}:
        raise SystemExit('Unexpected audit allowance')
    suffix = ('depends on axioms: [' + ', '.join(axioms) + ']'
              if axioms else 'does not depend on any axioms')
    expected.append("'" + row['name'] + "' " + suffix)
if not rows or lines != expected:
    raise SystemExit('Exact axiom inventory mismatch')
print('PASS', len(rows), 'exact axiom checks')
PY
"$bin/leanchecker" --fresh AxiomAudit
echo "PASS fresh kernel replay"
