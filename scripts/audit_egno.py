"""Rebuild the EGNO axiom ledger with 'lake env python scripts/audit_egno.py'.

First build books.Etingof_Tensor_Categories.Etingof_Tensor_Categories.
Each probe keeps the reader's imports, sections, notation and open namespaces.
Check that Coverage.md links to every numbered result and lists its actual checks.
"""

from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
import json
from pathlib import Path
import re
import subprocess

if __package__:
    from .check_egno_sources import check_sources
else:
    from check_egno_sources import check_sources

BOOK = Path("books/Etingof_Tensor_Categories")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
HEADING = re.compile(
    r"^-- (Theorem|Proposition|Lemma|Corollary|Conjecture|Question) "
    r"(\d+\.\d+\.\d+) · pp?\. ([\d–-]+)\. (.*(?:\n-- .*)*)", re.MULTILINE
)


def check_coverage():
    registry = (BOOK / "Coverage.md").read_text(encoding="utf-8")
    entries = [line for line in registry.splitlines() if "](Reading/Chapter" in line]
    expected = []
    by_chapter = {}
    for reader in sorted((BOOK / "Reading").glob("Chapter*.lean")):
        source = reader.read_text(encoding="utf-8")
        counts = Counter()
        by_chapter[int(reader.stem.removeprefix("Chapter"))] = counts
        for heading in HEADING.finditer(source):
            kind, ref, pages, paragraph = heading.groups()
            line = source.count("\n", 0, heading.start()) + 1
            folio = "pp." if "–" in pages else "p."
            link = f"[{ref}](Reading/{reader.name}#L{line})<br>{kind}, {folio} {pages}"
            paragraph = paragraph.replace("\n-- ", " ")
            if kind in {"Question", "Conjecture"}:
                status = kind
            elif paragraph.startswith("Withdrawn"):
                status = "Withdrawn"
            elif "Statement only." in paragraph:
                status = "Statement only"
            elif "Partial proof." in paragraph:
                status = "Partially proved"
            else:
                status = "Fully proved"
            body = re.split(r"\n(?:-- |/-!|end |section )", source[heading.end():], 1)[0]
            terms = re.findall(r"^#check (.+)$", body, re.MULTILINE)
            if status in {"Fully proved", "Partially proved"} and not terms:
                raise ValueError(f"No checked evidence for {ref}")
            names = "<br>".join(f"`{term}`" for term in terms) or "—"
            expected.append((link, status, names))
            counts[status] += 1
    for row, (link, status, names) in zip(entries, expected, strict=True):
        reference, statement, label, checks, scope, difficulty = row[2:-2].split(" | ")
        if (reference, label, checks) != (link, status, names):
            raise ValueError(f"Stale coverage entry for {link}")
        if not statement or not scope or (difficulty == "—") != (status in {"Fully proved", "Withdrawn"}):
            raise ValueError(f"Incomplete coverage entry for {link}")
    # A correct list of individual entries can still have a stale summary table.
    columns = ("Fully proved", "Partially proved", "Statement only", "Conjecture", "Question", "Withdrawn")
    by_chapter["All chapters"] = sum(by_chapter.values(), Counter())
    for chapter, counts in by_chapter.items():
        prefix = f"| [{chapter} ·" if isinstance(chapter, int) else "| **All chapters**"
        rows = [line for line in registry.splitlines() if line.startswith(prefix)]
        summary = [str(counts[label]) for label in columns] + [f"**{counts.total()}**"]
        if len(rows) != 1 or rows[0][2:-2].split(" | ")[1:] != summary:
            raise ValueError(f"Stale coverage summary for {chapter}: expected {summary}")
    with (BOOK / "SourceIndex.tsv").open(encoding="utf-8", newline="") as file:
        items = list(csv.DictReader(file, delimiter="\t"))
    groups = {
        "Definition": {"Definition"},
        "Theorem, proposition, lemma or corollary": {"Theorem", "Proposition", "Lemma", "Corollary"},
        "Conjecture or question": {"Conjecture", "Question"},
        "Example": {"Example"},
        "Exercise": {"Exercise"},
        "Remark": {"Remark"},
    }
    for label, kinds in groups.items():
        checks = [int(item["Checks"]) for item in items if item["Reader kind"] in kinds]
        row = f"| {label} | {len(checks)} | {sum(n > 0 for n in checks)} |"
        if row not in registry.splitlines():
            raise ValueError(f"Stale source summary. Expected {row}")
    print(f"{len(entries)} numbered coverage entries and chapter totals match their readers")


def audit(chapter):
    reader = BOOK / "Reading" / f"Chapter{chapter:02}.lean"
    commands = []
    checks = {}
    for number, line in enumerate(reader.read_text(encoding="utf-8").splitlines(), 1):
        if not line.startswith(("#check ", "#synth ")):
            commands.append(line)
            continue
        term = line.removeprefix("#check ").strip()
        name = term
        if term.startswith("#synth "):
            name = f"auditInstance{number}"
            commands.append(f"noncomputable def {name} : {term.removeprefix('#synth ')} := inferInstance")
        elif " " in term:
            # Elaborate the entire expression, including its synthesized instances.
            name = f"auditExpression{number}"
            commands.append(f"def {name} := {term}")
        commands.append(f"#print axioms {name}")
        checks[len(commands)] = (number, term, name != term)

    result = subprocess.run(
        ["lean", "--stdin", "--json"], input="\n".join(commands).encode(), stdout=subprocess.PIPE
    )
    rows = {}
    for message in result.stdout.splitlines():
        info = json.loads(message)
        data = info["data"]
        if info["severity"] == "error":
            raise RuntimeError(f"{reader} {info['pos']}\n{data}")
        match = re.fullmatch(
            r"'(.+?)' (?:does not depend on any axioms|depends on axioms:\s*\[(.*?)\])",
            data.strip(), re.DOTALL
        )
        if not match:
            continue
        line = info["pos"]["line"]
        number, term, expression = checks[line]
        if line in rows:
            raise ValueError(f"{reader}:{number} has multiple resolutions for {term}")
        axioms = sorted((match[2] or "").replace(",", " ").split())
        resolved = "(expression)" if expression else match[1]
        rows[line] = (reader.name, number, term, resolved, ", ".join(axioms) or "none")
    result.check_returncode()
    if checks.keys() != rows.keys():
        raise ValueError(f"Missing reports in {reader}: {checks.keys() - rows.keys()}")
    return [rows[n] for n in sorted(rows)]


def main():
    check_sources()
    check_coverage()
    with ThreadPoolExecutor(max_workers=2) as pool:
        rows = [row for chapter in pool.map(audit, range(1, 10)) for row in chapter]
    counts = Counter(row[-1] for row in rows)
    with (BOOK / "Axioms.tsv").open("w", encoding="utf-8", newline="") as file:
        table = csv.writer(file, delimiter="\t", lineterminator="\n")
        table.writerow(["Reader", "Line", "Check", "Resolved declaration", "Axioms"])
        table.writerows(rows)
    print(f"{len(rows)} checks across nine readers")
    for axioms, count in sorted(counts.items()):
        print(f"{count:4}  {axioms}")
    extra = {a for group in counts for a in group.split(", ")} - STANDARD - {"none"}
    if extra:
        raise SystemExit(f"Review additional axioms in Axioms.tsv: {sorted(extra)}")


if __name__ == "__main__":
    main()
