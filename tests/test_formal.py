"""Fast failure controls. The actual pinned build runs in the formal workflow."""
import contextlib
import io
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from formal import verify as checks


class FormalChecks(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix="TLCA-8-check-test-")
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        (self.root / "FrontierResearch").mkdir()
        (self.root / "FrontierResearch.lean").write_text("import FrontierResearch.Core\n")
        (self.root / "FrontierResearch/Core.lean").touch()
        (self.root / "AxiomAudit.lean").write_text("import FrontierResearch\n")
        (self.root / "lean-toolchain").write_text("v4.33.1")
        self.items = [{"name": n, "module": "FrontierResearch", "allowed_axioms": []}
                      for n in sorted(checks.REQUIRED)]
        self.save()

    def save(self):
        (self.root / "audit.json").write_text(json.dumps({"version": 1, "declarations": self.items}))

    def test_source_order_and_unreachable_modules(self):
        self.assertEqual(checks.order(self.root), [Path("FrontierResearch/Core.lean"),
                          Path("FrontierResearch.lean"), Path("AxiomAudit.lean")])
        (self.root / "FrontierResearch/Orphan.lean").touch()
        with self.assertRaisesRegex(ValueError, "unreachable"):
            checks.order(self.root)

    def test_cycles_and_missing_imports(self):
        for dep in ["AxiomAudit", "Missing"]:
            (self.root / "FrontierResearch/Core.lean").write_text("import " + dep)
            with self.assertRaisesRegex(ValueError, "cyclic or unknown"):
                checks.order(self.root)

    def test_inventory_requires_each_theorem_once(self):
        self.items.append(self.items[0])
        self.save()
        with self.assertRaisesRegex(ValueError, "duplicate"):
            checks.inventory(self.root)
        self.items = self.items[:-2]
        self.save()
        with self.assertRaisesRegex(ValueError, "missing required"):
            checks.inventory(self.root)

    def test_extra_axioms_rejected_even_if_listed(self):
        for ax in ["sorryAx", "Lean.ofReduceBool", "unproven"]:
            self.items[0]["allowed_axioms"] = [ax]
            self.save()
            with self.assertRaisesRegex(ValueError, "unexpected axiom"):
                checks.inventory(self.root)

    def run_fixture(self, version="4.33.1", extra="", fail=""):
        self.calls = []
        output = "\n".join(checks.inventory(self.root)) + "\n" + extra

        def command(cmd, *, cwd, env, **kwargs):
            self.assertNotEqual(self.root, Path(cwd))
            self.assertEqual(env["LEAN_PATH"], cwd)
            self.calls.append([str(x) for x in cmd])
            if fail and Path(cmd[-1]).name == fail:
                raise subprocess.CalledProcessError(1, cmd)
            return subprocess.CompletedProcess(cmd, 0, output)

        with patch.object(subprocess, "check_output", side_effect=[
                "/tools", "Lean (version " + version + ", test)"]), \
                patch.object(subprocess, "run", side_effect=command), \
                contextlib.redirect_stdout(io.StringIO()):
            checks.check(self.root)

    def test_requires_matching_pin_and_runtime(self):
        with self.assertRaisesRegex(ValueError, "unexpected Lean"):
            self.run_fixture(version="4.33.0")
        (self.root / "lean-toolchain").write_text("v4.33.0")
        with self.assertRaisesRegex(ValueError, "incorrect toolchain"):
            self.run_fixture()

    def test_build_or_replay_failure_is_fatal(self):
        for name in ["Core.lean", "AxiomAudit.lean", "AxiomAudit"]:
            with self.assertRaises(subprocess.CalledProcessError):
                self.run_fixture(fail=name)

    def test_unexpected_audit_output_is_fatal(self):
        with self.assertRaisesRegex(ValueError, "exact axiom"):
            self.run_fixture(extra="unexpected result\n")

    def test_replays_whole_audit_in_clean_directory(self):
        with patch.dict(os.environ, LEAN_PATH="old-build"):
            self.run_fixture()
        self.assertEqual(self.calls[-1], ["/tools/bin/leanchecker", "--fresh", "AxiomAudit"])
        self.assertEqual(len(self.calls), 4)
        for cmd in self.calls[:-1]:
            self.assertIn("-DwarningAsError=true", cmd)


if __name__ == "__main__":
    unittest.main()
