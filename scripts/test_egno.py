"""Run the standalone EGNO Lean clients after building the chapter readers.

From the repository root, use 'lake env python scripts/test_egno.py'.
Pass individual Tests/EGNO*.lean paths to run a subset.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
from pathlib import Path
import re
import subprocess
import sys

from audit_egno import STANDARD


def check(path, *, options=()):
    run = subprocess.run(
        ["lean", "-j2", "--json", *options, str(path)],
        capture_output=True, text=True, encoding="utf-8",
    )
    errors = []
    reports = 0
    for line in run.stdout.splitlines():
        message = json.loads(line)
        data = message["data"]
        if message["severity"] == "error":
            errors.append(f"{path}:{message['pos']['line']} {data}")
        elif message["severity"] == "warning":
            print(f"{path}:{message['pos']['line']} warning: {data}", file=sys.stderr)
        if match := re.fullmatch(
            r"'.+?' (?:does not depend on any axioms|depends on axioms:\s*\[(.*?)\])",
            data.strip(), re.DOTALL,
        ):
            reports += 1
            axioms = set((match[1] or "").replace(",", " ").split())
            if extra := axioms - STANDARD:
                errors.append(f"{path}: unexpected axioms {sorted(extra)} in {data}")
    if run.returncode:
        errors.append(run.stderr.strip() or f"Lean exited with status {run.returncode}")
    return reports, errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4, help="number of clients to check in parallel")
    parser.add_argument("clients", type=Path, nargs="*", help="paths of specific Lean clients")
    args = parser.parse_args()
    clients = args.clients or sorted(Path("Tests").glob("EGNO*.lean"))
    if not clients:
        parser.error("No EGNO clients found. Run from the CatLib repository root.")
    failed = 0
    total = 0
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        runs = {pool.submit(check, path): path for path in clients}
        for run in as_completed(runs):
            reports, errors = run.result()
            total += reports
            failed += bool(errors)
            print(f"{runs[run]}: {'FAILED' if errors else 'ok'} ({reports} axiom reports)", flush=True)
            for error in errors:
                print(error, file=sys.stderr)
    print(f"{len(clients) - failed}/{len(clients)} clients passed with {total} axiom reports")
    return int(bool(failed))


if __name__ == "__main__":
    raise SystemExit(main())
