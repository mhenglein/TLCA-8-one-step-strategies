#!/usr/bin/env python3
"""Run the same standalone proof check used by CI and formal/check.sh."""
from pathlib import Path
from runpy import run_path

if __name__ == "__main__":
    run_path(str(Path(__file__).resolve().parents[1] / "formal" / "verify.py"), run_name="__main__")
