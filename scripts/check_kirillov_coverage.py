"""Check both Kirillov coverage tables against the readers from the Lake root.

This checks the inventory and source links. Lean checks the cited mathematics.
"""

from collections import Counter
from pathlib import Path
import re

BOOKS = [
    "Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors",
    "Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras",
]
RESULTS = ("Proved", "Partial", "Open")
MARKER = re.compile(r"\bstatement(?:[ \t]+|[ \t]*\n[ \t]*--[ \t]+)only\b", re.I)
ROW = re.compile(r"^\| \[([^]]+)\]\((Reading/\w+\.lean)#L(\d+)\) \| [^|]+ \| (\w+) \|", re.M)
SUMMARY = re.compile(r"^\| \[[^]]+\]\((Reading/\w+\.lean)\) \| (.+) \|$", re.M)
EGNO = re.compile(r"\[`([^`]+)`\]\((\.\./Etingof_[^#]+)#L(\d+)\)")


def read(path):
    return path.read_text(encoding="utf-8-sig")


def totals(counts):
    values = [sum(counts.values())] + [counts[r] for r in RESULTS]
    return " | ".join(map(str, values))


def check(book):
    directory = Path("books") / book
    root = read(directory / (book + ".lean"))
    report = read(directory / "Coverage.md")
    chapters = re.findall(r"^public import books\.\w+\.Reading\.(\w+)", root, re.M)
    sources = {f"Reading/{c}.lean": read(directory / "Reading" / (c + ".lean")) for c in chapters}
    rows = ROW.findall(report)
    order = {path: i for i, path in enumerate(sources)}
    positions = [(order[path], int(n)) for _, path, n, _ in rows]
    if positions != sorted(set(positions)):
        raise ValueError(f"{book} has duplicate links or rows out of book order")
    counts = Counter()
    summaries = {}
    for path, source in sources.items():
        lines = source.splitlines()
        section = Counter()
        pending = []
        for label, file, number, result in rows:
            if file != path:
                continue
            if result not in RESULTS:
                raise ValueError(f"Unknown result for {label}: {result}")
            section[result] += 1
            if result != "Proved":
                pending.append(int(number))
            elif label not in lines[int(number) - 1]:
                raise ValueError(f"Stale link for {label} at {file}:{number}")
        actual = [source.count("\n", 0, m.start()) + 1 for m in MARKER.finditer(source)]
        if actual != pending:
            raise ValueError(f"{directory / path} has unmatched lines {sorted(set(actual) ^ set(pending))}")
        if section:
            summaries[path] = totals(section)
            counts.update(section)
    if summaries != dict(SUMMARY.findall(report)) or f"| **Total** | {totals(counts)} |" not in report:
        raise ValueError(f"Check section totals in {directory / 'Coverage.md'}")
    for name, file, number in EGNO.findall(report):
        if name not in read(directory / file).splitlines()[int(number) - 1]:
            raise ValueError(f"Stale EGNO link for {name} at {file}:{number}")
    print(f"{book} | {totals(counts)} | {counts['Partial'] + counts['Open']}")


if __name__ == "__main__":
    print("Reader | Reviewed | Proved | Partial | Open | Remaining")
    for title in BOOKS:
        check(title)
