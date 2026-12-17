"""Add CatLib headers to new Lean sources, either by path or from the Git index."""

import argparse
from codecs import BOM_UTF8
from datetime import datetime
import os
from pathlib import Path
import re
import subprocess


SOURCES = ("*.lean", ":!vendor/**", ":!.lake/**")


def git(*args, data=None):
    return subprocess.check_output(["git", *args], input=data)


def header(path, author):
    # Python before 3.12 exposes Windows creation time as st_ctime.
    stat = path.stat() if path.is_file() else None
    birth = getattr(stat, "st_birthtime", None)
    if birth is None and os.name == "nt" and stat:
        birth = stat.st_ctime
    created = (datetime.fromtimestamp(birth) if birth is not None else datetime.now()).astimezone()
    stamp = created.isoformat(sep=" ", timespec="seconds")
    return (
        f"/-\nCopyright (c) {created.year} {author}.\n"
        f"Authors: {author}\nCreated: {stamp[:-6]} {stamp[-6:]}\n-/\n"
    ).encode()


def prepend(source, prefix):
    body = source.removeprefix(BOM_UTF8)
    first = body.lstrip().partition(b"-/")[0]
    tags = (b"Copyright", b"Authors:", b"Created:")
    if first.startswith(b"/-") and any(tag in first for tag in tags):
        return source
    if body.partition(b"\n")[0].endswith(b"\r"):
        prefix = prefix.replace(b"\n", b"\r\n")
    return (BOM_UTF8 if source.startswith(BOM_UTF8) else b"") + prefix + body


def update_file(path, prefix):
    source = path.read_bytes()
    updated = prepend(source, prefix)
    if updated != source:
        path.write_bytes(updated)


def staged_files(status):
    changes = git("diff", "--cached", "--raw", "--no-abbrev", f"--diff-filter={status}",
                  "-z", "--", *SOURCES)
    fields = iter(changes.split(b"\0")[:-1])
    for entry, name in zip(fields, fields):
        _, mode, before, after, _ = entry.decode().split()
        if mode in ("100644", "100755"):
            yield name.decode(), mode, before, after


def update_index(author):
    for name, mode, _, oid in staged_files("A"):
        path = Path(name)
        source = git("cat-file", "blob", oid)
        prefix = header(path, author)
        updated = prepend(source, prefix)
        if updated == source:
            continue
        # Never stage the working copy. It may contain additional, unstaged edits.
        if not path.is_symlink() and path.is_file():
            update_file(path, prefix)
        blob = git("hash-object", "-w", "--stdin", data=updated).decode().strip()
        git("update-index", "--cacheinfo", mode, blob, name)
        print(f"Added Lean header to {name}")


def sync_index():
    # A path-limited commit uses a temporary index. Its real index can still
    # hold the new file without the header, staging a deletion for next time.
    added = git("diff-tree", "--root", "-r", "--no-commit-id", "--name-only",
                "--diff-filter=A", "-z", "HEAD", "--", *SOURCES).decode().split("\0")
    for name, mode, head, staged in staged_files("M"):
        if name not in added:
            continue
        committed = git("cat-file", "blob", head)
        source = git("cat-file", "blob", staged)
        prefix = re.match(rb"/-\r?\nCopyright \(c\) [^\n]+\nAuthors: [^\n]+\nCreated: [^\n]+\n-/\r?\n",
                          committed.removeprefix(BOM_UTF8))
        if prefix and prepend(source, prefix[0].replace(b"\r\n", b"\n")) == committed:
            git("update-index", "--cacheinfo", mode, head, name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--staged", action="store_true", help="process new files in the Git index")
    mode.add_argument("--sync-index", action="store_true", help="sync headers after a path-limited commit")
    mode.add_argument("files", nargs="*", type=Path, default=[])
    args = parser.parse_args()
    if args.sync_index:
        sync_index()
        raise SystemExit
    author = git("var", "GIT_AUTHOR_IDENT").decode().rsplit(" <", 1)[0]
    if args.staged:
        update_index(author)
    else:
        for path in args.files:
            if path.is_symlink():
                continue
            path = path.resolve().relative_to(Path.cwd())
            if path.suffix == ".lean" and path.parts[0] not in ("vendor", ".lake"):
                update_file(path, header(path, author))
