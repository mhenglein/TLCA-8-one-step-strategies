#!/usr/bin/env python3
"""Compile every proof in a clean directory, audit exact axioms and replay."""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

FORMAL = Path(__file__).resolve().parent
VERSION = "4.33.1"
STANDARD = {"propext", "Quot.sound", "Classical.choice"}
REQUIRED = {"FrontierResearch.tlcaEight", "FrontierResearch.Contracts.four",
            "FrontierResearch.Eff.effectiveStrategies", "FrontierResearch.noTotalSelector"}


def inventory(root: Path) -> list[str]:
    data = json.loads((root / "audit.json").read_text())
    if not isinstance(data, dict) or data.get("version") != 1 or not isinstance(data.get("declarations"), list):
        raise ValueError("invalid audit format")
    expected = []
    names = set()
    for row in data["declarations"]:
        name = row["name"]
        axioms = row["allowed_axioms"]
        if (row["module"] != "FrontierResearch" or not re.fullmatch(r"FrontierResearch(?:\.[A-Za-z_]\w*)+", name)
                or name in names):
            raise ValueError(f"invalid or duplicate declaration {name}")
        if not isinstance(axioms, list) or len(axioms) != len(set(axioms)) or set(axioms) - STANDARD:
            raise ValueError(f"unexpected axiom allowance for {name}")
        names.add(name)
        suffix = ("depends on axioms: [" + ", ".join(axioms) + "]"
                  if axioms else "does not depend on any axioms")
        expected.append(f"'{name}' {suffix}")
    if REQUIRED - names:
        raise ValueError(f"missing required declarations {sorted(REQUIRED - names)}")
    return expected


def order(root: Path) -> list[Path]:
    """The audit imports the whole release. Reject orphaned source files."""
    paths = [root / "FrontierResearch.lean", root / "AxiomAudit.lean",
             *(root / "FrontierResearch").rglob("*.lean")]
    files = {".".join(p.relative_to(root).with_suffix("").parts): p for p in paths}
    done = {}
    active = set()

    def visit(name: str) -> None:
        if name in done:
            return
        if name in active or name not in files:
            raise ValueError(f"cyclic or unknown import {name}")
        active.add(name)
        for dep in re.findall(r"^import\s+(\S+)", files[name].read_text(), re.M):
            visit(dep)
        active.remove(name)
        done[name] = files[name].relative_to(root)

    visit("AxiomAudit")
    if files.keys() - done.keys():
        raise ValueError(f"unreachable proof sources {sorted(files.keys() - done.keys())}")
    return list(done.values())


def check(root: Path) -> None:
    if (root / "lean-toolchain").read_text().strip() != "v" + VERSION:
        raise ValueError("incorrect toolchain pin")
    expected = inventory(root)
    sources = order(root)
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=root, text=True).strip()
    tools = Path(prefix) / "bin"
    version = subprocess.check_output([tools / "lean", "--version"], cwd=root, text=True).strip()
    if not version.startswith(f"Lean (version {VERSION},"):
        raise ValueError(f"unexpected Lean version {version}")
    print(version, flush=True)
    with tempfile.TemporaryDirectory(prefix="TLCA-8-replay-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        for src in sources:
            dest = Path(tmp) / src
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(root / src, dest)
            cmd = [tools / "lean", "-DwarningAsError=true", "-o", src.with_suffix(".olean"), src]
            if src.name == "AxiomAudit.lean":
                result = subprocess.run(cmd, cwd=tmp, env=env, text=True, stdout=subprocess.PIPE)
                print(result.stdout, end="", flush=True)
                result.check_returncode()
                if result.stdout.splitlines() != expected:
                    raise ValueError("exact axiom inventory mismatch")
            else:
                subprocess.run(cmd, cwd=tmp, env=env, check=True)
        print(f"PASS {len(expected)} exact axiom checks", flush=True)
        subprocess.run([tools / "leanchecker", "--fresh", "AxiomAudit"], cwd=tmp, env=env, check=True)
        print("PASS fresh kernel replay")


if __name__ == "__main__":
    try:
        check(FORMAL)
    except (OSError, subprocess.CalledProcessError, ValueError, KeyError, TypeError) as exc:
        raise SystemExit(f"formal check failed: {exc}") from exc
