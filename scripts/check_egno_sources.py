"""Compare the EGNO readers with the supplied edition and correction sheet.

Run from the Lake root. No PDF text or page images are stored. Without PDF
arguments the checked-in inventory is the baseline for the reader comparison.
"""

import argparse
from collections import Counter
import csv
from pathlib import Path
import re

BOOK = Path("books/Etingof_Tensor_Categories")
INDEX = BOOK / "SourceIndex.tsv"
COLUMNS = ["Reference", "Book page", "Printed kind", "Reader kind", "Reader", "Line", "Checks"]
ITEM = re.compile(r"^-- (\w+) (\d+\.\d+\.\d+) · pp?\. (\d+)[–\d-]*\. (.+)")
SECTION = re.compile(r"^/-! ### §(\d+\.\d+)\. ")
SUBSECTION = re.compile(r"^-- §(\d+\.\d+\.\d+)\b.*?pp?\. (\d+)")
RESULTS = {"Theorem", "Lemma", "Proposition", "Corollary"}


def printed_headings(pdf):
    """Use the typography of the book, excluding running heads and references in prose."""
    for page in range(1, 325):
        # In this edition printed page 1 is PDF page 18.
        for block in pdf[page + 16].get_text("dict")["blocks"]:
            lines = block.get("lines", [])
            for i, line in enumerate(lines):
                first = line["spans"][0]
                if first["font"] == "CMBX10":
                    m = re.fullmatch(r"(\d+\.\d+(?:\.\d+)?)\.", first["text"])
                    if m:
                        kind = "Section" if m[1].count(".") == 1 else "Subsection"
                        yield "§" + m[1], str(page), kind
                elif first["font"] == "CMCSC10" and first["text"] != "Proof.":
                    # Exercise 2.10.15 has its number in the next PDF text line.
                    text = " ".join(s["text"] for l in lines[i:i+2] for s in l["spans"])
                    match = re.match(r"(\w+)\s+(\d+\.\d+\.\d+)\b", text)
                    if not match:
                        raise ValueError(f"Unrecognized small caps on page {page}: {text[:40]}")
                    yield match[2], str(page), match[1]


def correction_pages(pdf):
    for i, page in enumerate(pdf, 1):
        for bullet in page.get_text().split("•")[1:]:
            match = re.match(r"\s*pp?\.\s*([\d–]+(?: and \d+)?),", bullet)
            if not match:
                raise ValueError(f"Unrecognized correction on page {i}")
            yield str(i), match[1]


def reader_headings():
    for chapter in range(1, 10):
        reader = BOOK / "Reading" / f"Chapter{chapter:02}.lean"
        lines = reader.read_text(encoding="utf-8").splitlines()
        for i, line in enumerate(lines):
            if match := SECTION.match(line):
                yield "§" + match[1], None, "Section", reader.name, str(i + 1), "—"
            elif match := SUBSECTION.match(line):
                yield "§" + match[1], match[2], "Subsection", reader.name, str(i + 1), "—"
            elif match := ITEM.match(line):
                kind, ref, page, _ = match.groups()
                j = i + 1
                # A local section can introduce variables for a specialized check.
                checks = 0
                while j < len(lines) and lines[j].strip() and not ITEM.match(lines[j]):
                    checks += lines[j].startswith("#check ")
                    j += 1
                if not checks and kind in RESULTS | {"Definition"} and ref != "8.10.5":
                    raise ValueError(f"Missing direct check at {ref}")
                if ref == "8.10.5" and "Withdrawn" not in line:
                    raise ValueError("Lemma 8.10.5 was withdrawn")
                yield ref, page, kind, reader.name, str(i + 1), str(checks)


def compare(printed):
    rows = []
    for (ref, page, kind), reader in zip(printed, reader_headings(), strict=True):
        label, folio, actual, name, line, checks = reader
        corrected = "Example" if ref == "4.9.6" else kind
        expected = f"Chapter0{ref.lstrip('§')[0]}.lean"
        if (label, folio or page, actual, name) != (ref, page, corrected, expected):
            raise ValueError(f"Expected {kind} {ref} p. {page}, found {reader} instead")
        rows.append([ref, page, kind, actual, name, line, checks])
    if len({row[0] for row in rows}) != len(rows):
        raise ValueError("Duplicate reference")
    return rows


def check_errata(refs, pages):
    with (BOOK / "Errata.tsv").open(encoding="utf-8", newline="") as file:
        corrections = list(csv.reader(file, delimiter="\t"))[1:]
    for i, (number, _, _, ref, summary) in enumerate(corrections, 1):
        if str(i) != number or ref not in refs | {"Bibliography", "Index"} or not summary:
            raise ValueError(f"Invalid correction {i} at {ref}")
    if pages is not None and [(r[1], r[2]) for r in corrections] != pages:
        raise ValueError("Errata.tsv is out of order or missing corrections")
    if len(corrections) != 240:
        raise ValueError("This edition has 240 corrections")
    print(f"{len(corrections)} corrections indexed")


def check_sources(book=None, errata=None, write=False):
    if book:
        import fitz  # PyMuPDF, needed only to re-extract the sources

        with fitz.open(book) as pdf:
            printed = list(printed_headings(pdf))
        with fitz.open(errata) as pdf:
            pages = list(correction_pages(pdf))
    else:
        with INDEX.open(encoding="utf-8", newline="") as file:
            baseline = list(csv.reader(file, delimiter="\t"))
        printed = [row[:3] for row in baseline[1:]]
        pages = None

    rows = compare(printed)
    check_errata({r[0] for r in rows}, pages)
    if len(rows) != 1355:
        raise ValueError("Expected 146 sections, 28 subsections and 1181 numbered items")
    if write:
        with INDEX.open("w", encoding="utf-8", newline="") as file:
            csv.writer(file, delimiter="\t", lineterminator="\n").writerows([COLUMNS, *rows])
    else:
        with INDEX.open(encoding="utf-8", newline="") as file:
            if list(csv.reader(file, delimiter="\t")) != [COLUMNS, *rows]:
                raise ValueError("Stale SourceIndex.tsv. Recheck the PDFs with --write.")
    counts = Counter(r[3] for r in rows)
    print(f"{len(rows)} source headings in order across nine readers")
    for kind, count in sorted(counts.items()):
        checked = sum(r[3] == kind and r[6] not in {"—", "0"} for r in rows)
        note = "" if kind in {"Section", "Subsection"} else f" ({checked} with direct checks)"
        print(f"{kind}: {count}{note}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--book", type=Path)
    parser.add_argument("--errata", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if bool(args.book) != bool(args.errata) or (args.write and not args.book):
        parser.error("Supply both PDFs for a fresh comparison or --write.")
    check_sources(args.book, args.errata, args.write)
