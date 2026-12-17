"""Exercise the pre-commit hook in a disposable repository."""

from codecs import BOM_UTF8
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


class HeaderTest(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        for name in (".githooks/pre-commit", ".githooks/post-commit", "scripts/lean_headers.py"):
            target = self.root / name
            target.parent.mkdir(exist_ok=True)
            shutil.copy(Path(__file__).resolve().parents[1] / name, target)
        self.git("init", "-q")
        self.git("config", "core.hooksPath", ".githooks")
        self.git("config", "core.autocrlf", "true")
        self.git("config", "core.safecrlf", "false")
        self.git("config", "user.name", "Test Author")
        self.git("config", "user.email", "author@example.org")
        self.git("config", "commit.gpgsign", "false")

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.root)

    def test_partial_staging(self):
        path = self.root / "New file.lean"
        path.write_bytes(BOM_UTF8 + b"module\r\n")
        self.git("add", "--", path.name)
        with path.open("ab") as file:
            file.write(b"-- unstaged\r\n")
        self.git("commit", "-qm", "Add a module")
        committed = self.git("show", f"HEAD:{path.name}")
        self.assertRegex(committed, BOM_UTF8 + (
            rb"/-\nCopyright \(c\) \d{4} Test Author\.\nAuthors: Test Author\n"
            rb"Created: \d{4}-\d\d-\d\d \d\d:\d\d:\d\d [+-]\d\d:\d\d\n-/\nmodule\n\Z"))
        self.assertEqual(path.read_bytes(), committed.replace(b"\n", b"\r\n") + b"-- unstaged\r\n")
        self.git("commit", "-qam", "Commit the rest")
        self.assertEqual(self.git("show", f"HEAD:{path.name}"), committed + b"-- unstaged\n")

    def test_commit_by_path(self):
        other = self.root / "Other.lean"
        other.write_bytes(b"module\n")
        self.git("add", other.name)
        self.git("commit", "-qm", "First file")
        other.write_bytes(other.read_bytes() + b"-- separate change\n")
        path = self.root / "New.lean"
        path.write_bytes(b"module\n")
        self.git("add", other.name, path.name)
        self.git("commit", "-qm", "One path", "--only", "--", path.name)
        self.assertIn(b"Authors: Test Author", self.git("show", "HEAD:New.lean"))
        self.assertEqual(self.git("status", "--short", "--", path.name), b"")
        self.assertEqual(self.git("show", ":Other.lean"), other.read_bytes())
        self.assertNotEqual(self.git("show", "HEAD:Other.lean"), other.read_bytes())

    def test_explicit_paths_and_exclusions(self):
        sources = {"New.lean": b"module\n", "Port.lean": b"/-\nAuthors: Original\n-/\nmodule\n",
                   "vendor/V.lean": b"module\n", ".lake/L.lean": b"module\n"}
        for name, data in sources.items():
            (self.root / name).parent.mkdir(exist_ok=True)
            (self.root / name).write_bytes(data)
        subprocess.check_call([sys.executable, "scripts/lean_headers.py", *sources], cwd=self.root)
        new = (self.root / "New.lean").read_bytes()
        self.assertEqual(new.count(b"Authors: Test Author"), 1)
        sources["New.lean"] = new
        self.git("add", "-f", "--", *sources)
        self.git("commit", "-qm", "Keep existing headers")
        for name, data in sources.items():
            self.assertEqual(self.git("show", f"HEAD:{name}"), data)
            self.assertEqual((self.root / name).read_bytes(), data)


if __name__ == "__main__":
    unittest.main()
