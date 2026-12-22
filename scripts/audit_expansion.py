"""Check the readers in docs/papers/Expansion.md and their standalone clients.

Run from the repository root with 'lake env python scripts/audit_expansion.py'.
Pass paper numbers for a subset. --coverage-only skips Lean.
"""

import argparse
from collections import Counter
from pathlib import Path
import re
import subprocess

from test_egno import check


def registry():
    guide = Path("docs/papers/Expansion.md").read_text(encoding="utf-8")
    rows = re.findall(r"^(\d+)\. \[.+?\]\(\.\./\.\./papers/(\w+)/README\.md\)", guide, re.M)
    numbers = [int(n) for n, _ in rows]
    papers = [p for _, p in rows]
    if numbers != list(range(1, 53)) or len(set(papers)) != len(papers):
        raise SystemExit("Expected 52 distinct numbered readers in the expansion tracker")
    return dict(zip(numbers, papers))


def commands(path, command):
    source = path.read_text(encoding="utf-8")
    return Counter(re.findall(rf"^{command} (.+)$", source, re.M))


def coverage(papers):
    imports = Path("papers.lean").read_text(encoding="utf-8").splitlines()
    index = Path("papers/README.md").read_text(encoding="utf-8")
    clients = {}
    total = 0
    for number, name in papers.items():
        folder = Path("papers", name)
        if f"public import papers.{name}.Main" not in imports or name not in index:
            raise SystemExit(f"Missing import or index entry for {name}")
        reader = commands(folder / "Main.lean", "#check")
        guide = (folder / "README.md").read_text(encoding="utf-8")
        paths = dict.fromkeys(Path(p) for p in re.findall(r"Tests/\w+\.lean", guide))
        probes = Counter()
        for path in paths:
            tests = commands(path, "#print axioms")
            if not tests:
                raise SystemExit(f"No axiom checks in {path}")
            probes.update(tests)
            clients[path] = tests.total()
        if not reader or reader - probes:
            raise SystemExit(f"Review #{number} {name}, missing checks {list(reader - probes)}")
        total += reader.total()
    print(f"{len(papers)} readers, {total} #check entries, {len(clients)} clients, "
          f"{sum(clients.values())} axiom checks", flush=True)
    return clients


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("numbers", type=int, nargs="*")
    parser.add_argument("--coverage-only", action="store_true")
    args = parser.parse_args()
    papers = registry()
    if args.numbers:
        if unknown := set(args.numbers) - papers.keys():
            parser.error(f"Unknown paper numbers {sorted(unknown)}")
        papers = {n: papers[n] for n in args.numbers}
    clients = coverage(papers)
    if args.coverage_only:
        return
    subprocess.run(["lake", "build", *(f"papers.{p}.Main" for p in papers.values())], check=True)
    for path, expected in clients.items():
        count, errors = check(path, options=("-DautoImplicit=false",))
        if count != expected:
            errors.append(f"Expected {expected} axiom reports, received {count}")
        if errors:
            raise SystemExit(f"{path}\n" + "\n".join(errors))
        print(f"{path} passed with {count} axiom reports", flush=True)


if __name__ == "__main__":
    main()
