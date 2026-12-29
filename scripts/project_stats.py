"""Print the README statistics for committed sources. Use --write to refresh or --check to verify them."""

import argparse
from collections import Counter
from io import BytesIO
from pathlib import Path
import re
import subprocess
import tarfile


# Count explicit source commands, including private declarations. Exclude
# compiler-generated helpers, instances, examples and anonymous proofs.
DECL = re.compile(
    r"^[ \t]*(?:(?:@\[.*?\]|private|protected|public|noncomputable|unsafe|partial)\s+)*"
    r"(def|abbrev|theorem|lemma)\s+", re.MULTILINE
)
TOKEN = re.compile(r'/-|--[^\n]*|"(?:[^"\\]|\\.)*"')
BLOCK = re.compile(r'/-|-/')


def code(text):
    """Remove nested Lean comments while retaining line breaks and string literals."""
    out = []
    pos = 0
    depth = 0
    while match := (BLOCK if depth else TOKEN).search(text, pos):
        if not depth:
            out.append(text[pos:match.start()])
        token = match[0]
        if token == "/-":
            if not depth:
                start = match.start()
            depth += 1
        elif token == "-/":
            depth -= 1
            if not depth:
                out.append(" " + "\n" * text[start:match.end()].count("\n"))
        elif token.startswith('"'):
            out.append(token)
        pos = match.end()
    if depth:
        raise ValueError("Unclosed block comment")
    return "".join(out) + text[pos:]


def statistics():
    files = subprocess.check_output(["git", "ls-tree", "-r", "--name-only", "HEAD"], encoding="utf-8")
    lean = [f for f in files.splitlines() if f.endswith(".lean")]
    core = [f for f in lean if f.startswith("CatLib/")]
    areas = Counter(f.split("/")[1] for f in core)
    counts = Counter()
    lines = 0
    archive = subprocess.check_output(["git", "archive", "HEAD", "CatLib"])
    with tarfile.open(fileobj=BytesIO(archive)) as tar:
        for entry in tar:
            if not entry.name.endswith(".lean"):
                continue
            source = code(tar.extractfile(entry).read().decode("utf-8"))
            counts.update(DECL.findall(source))
            lines += sum(bool(line.strip()) for line in source.splitlines())
    major = areas.most_common(12)
    rows = [
        f"| [{a}](CatLib/{a}/) | {n:,} | [{b}](CatLib/{b}/) | {m:,} |"
        for (a, n), (b, m) in zip(major[:6], major[6:])
    ]
    return "\n".join([
        "| Core modules | Definitions | Theorems and lemmas | Lines of Lean code |",
        "| ---: | ---: | ---: | ---: |",
        f"| **{len(core):,}** | **{counts['def'] + counts['abbrev']:,}** "
        f"| **{counts['theorem'] + counts['lemma']:,}** | **{lines:,}** |",
        "",
        "<details>",
        f"<summary>Inside the core library and the {len(lean):,} Lean files in the repository</summary>",
        "",
        "| Core directory | Modules | Core directory | Modules |",
        "| --- | ---: | --- | ---: |",
        *rows,
        "",
        "Core counts cover CatLib/ only. Definitions include abbreviations. The script counts",
        "explicit declarations in source files and excludes blank and comment-only lines.",
        "The repository total also includes readers, tests, scripts and vendored libraries.",
        "",
        "</details>",
    ])


def reader_count(source, root):
    """Count distinct public subject or paper imports, including only main paper readers."""
    suffix = r"\.Main" if root == "papers" else ""
    pattern = rf"^public import {re.escape(root)}\.(\w+){suffix}[ \t]*$"
    return len(set(re.findall(pattern, code(source), re.MULTILINE)))


def refresh_readme(text, table, subjects, papers):
    before, rest = text.split("<!-- core-stats -->")
    _, after = rest.split("<!-- /core-stats -->")
    for label, count in (("subjects", subjects), ("indexed papers", papers)):
        before, hits = re.subn(rf"\*\*[0-9,]+ {label}\*\*", f"**{count:,} {label}**", before)
        if hits != 1:
            raise ValueError(f"Expected one README count for {label}")
    return before + "<!-- core-stats -->\n" + table + "\n<!-- /core-stats -->" + after


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    table = statistics()
    print(table)
    if args.write or args.check:
        counts = [
            reader_count(subprocess.check_output(
                ["git", "show", f"HEAD:{root}.lean"], encoding="utf-8"), root)
            for root in ("results", "papers")
        ]
        readme = Path("README.md")
        text = readme.read_text(encoding="utf-8")
        updated = refresh_readme(text, table, *counts)
        if args.write:
            readme.write_text(updated, encoding="utf-8")
        elif updated != text:
            raise SystemExit("README statistics differ from HEAD. Run python scripts/project_stats.py --write")
