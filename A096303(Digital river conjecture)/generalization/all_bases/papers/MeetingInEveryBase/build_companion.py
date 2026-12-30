"""Package the paper with its exact technical supplement. Python 3.10+, no dependencies."""
from __future__ import annotations

import argparse
import hashlib
import io
from pathlib import Path, PurePosixPath
import posixpath
import re
import subprocess
import tarfile
from urllib.parse import unquote
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent.parent.parent.parent
ARTICLE = "MeetingInEveryBase"
TEX = HERE / (ARTICLE + ".tex")
TARGET = HERE / (ARTICLE + "-companion.zip")
PREFIX = ARTICLE + "/"
PAPER_FILES = (ARTICLE + ".tex", ARTICLE + ".pdf", "LICENSE.md",
               "README.md", "verify_article.py", "build_companion.py")
META = "MANIFEST.sha256"
MD_LINK = re.compile(r"\]\((?:<([^>]+)>|((?:[^()\s]|\([^()\s]*\))*))\)")
PROJECT_DIRS = re.compile(
    r"^generalization/(?:base0[3-9]|base10|zero_cycle|power_family|all_bases)/(?:notes|lean)/"
)


def revision() -> str:
    text = TEX.read_text(encoding="utf-8")
    found = re.findall(r"\\newcommand\{\\rev\}\{([0-9a-f]{40})\}", text)
    if len(found) != 1:
        raise ValueError("Expected one full revision in the article.")
    return found[0]


def snapshot(rev: str) -> dict[str, bytes]:
    # Limit collection to committed material in the two proof directories.
    buf = subprocess.check_output(
        ["git", "archive", "--format=tar", rev, "--", "lean", "generalization"],
        cwd=PROJECT,
    )
    with tarfile.open(fileobj=io.BytesIO(buf), mode="r:") as tar:
        return {item.name: tar.extractfile(item).read() for item in tar if item.isfile()}


def safe(name: str) -> bool:
    p = PurePosixPath(name)
    return (
        not p.is_absolute() and ".." not in p.parts and "\\" not in name
        and ":" not in name and p.as_posix() == name
        and p.name not in {"AGENTS.md", "CLAUDE.md", ".gitignore", ".gitattributes"}
        and p.suffix.lower() not in {".zip", ".exe", ".dll", ".olean", ".log"}
    )


def primary(name: str) -> bool:
    if not safe(name):
        return False
    return (name.startswith("lean/") or PROJECT_DIRS.match(name) is not None or name in {
        "generalization/PROOF_INDEX.md",
        "generalization/README.md",
        "generalization/RESEARCH_MAP.ko.md",
        "generalization/all_bases/companion/LICENSE",
    })


def local_references(name: str, data: bytes):
    if not name.endswith(".md"):
        return
    for first, second in MD_LINK.findall(data.decode("utf-8-sig")):
        link = unquote((first or second).split("#")[0])
        if not link or ":" in link:
            continue
        yield posixpath.normpath(posixpath.join(posixpath.dirname(name), link))


def collect() -> dict[str, bytes]:
    rev = revision()
    tree = snapshot(rev)
    kept = {p: data for p, data in tree.items() if primary(p)}
    if "generalization/all_bases/notes/rivers/AllBases.md" not in kept:
        raise ValueError("Run in the digital river project with the cited revision available.")
    # Include the few earlier papers and notes referenced by the technical notes.
    todo = list(kept)
    while todo:
        p = todo.pop()
        for dst in local_references(p, kept[p]):
            if dst in kept or any(q.startswith(dst + "/") for q in kept):
                continue
            if not safe(dst) or dst not in tree:
                raise ValueError(f"Unresolved local reference in {p}: {dst}")
            kept[dst] = tree[dst]
            todo.append(dst)

    for p in PAPER_FILES:
        data = (HERE / p).read_bytes()
        kept[p] = data if p.endswith(".pdf") else data.replace(b"\r\n", b"\n")
    kept["REVISION.txt"] = (rev + "\n").encode("ascii")
    # No tracked historical upload archives or local build products are copied.
    return kept


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def manifest(entries: dict[str, bytes]) -> bytes:
    rows = [f"{digest(entries[p])}  {p}\n" for p in sorted(entries)]
    return "".join(rows).encode("utf-8")


def verify(archive: Path) -> None:
    with ZipFile(archive) as zf:
        names = zf.namelist()
        if (len(names) != len(set(names)) or
                not all(p.startswith(PREFIX) and safe(p[len(PREFIX):]) for p in names)):
            raise ValueError("Unexpected paths or duplicate names.")
        entries = {p[len(PREFIX):]: zf.read(p) for p in names}
    actual = entries.pop(META)
    if actual != manifest(entries):
        raise ValueError("Checksum validation failed.")
    required = set(PAPER_FILES) | {
        "REVISION.txt", "generalization/all_bases/lean/GeneralCheck.lean",
        "generalization/all_bases/notes/rivers/verify_finite_entrance.py",
        "generalization/all_bases/notes/rivers/verify_matched_rows.py",
        "generalization/all_bases/notes/comparison/verify_interval_band.py",
        "generalization/all_bases/notes/rivers/verify_common_depth.py",
        "generalization/all_bases/notes/comparison/verify_divisor_envelope.py",
    }
    if required - entries.keys():
        raise ValueError(f"Missing files: {sorted(required - entries.keys())}")
    rev = entries["REVISION.txt"].decode("ascii").strip()
    if rev != revision() or entries[TEX.name] != TEX.read_bytes().replace(b"\r\n", b"\n"):
        raise ValueError("The enclosed article is from a different source revision.")
    if entries[ARTICLE + ".pdf"] != (HERE / (ARTICLE + ".pdf")).read_bytes():
        raise ValueError("The enclosed PDF differs from the one beside this script.")
    file_set = set(entries)
    dirs = {q.as_posix() for p in entries for q in PurePosixPath(p).parents}
    index = file_set | dirs
    links = 0
    for p, data in entries.items():
        for dst in local_references(p, data):
            if dst not in index:
                raise ValueError(f"Broken reference from {p} to {dst}")
            links += 1
    print(f"Verified {len(entries)} files and {links} local links at {rev}.")
    print("SHA-256", digest(archive.read_bytes()))


def build() -> None:
    entries = collect()
    entries[META] = manifest(entries)
    output = io.BytesIO()
    with ZipFile(output, "w", ZIP_DEFLATED, compresslevel=9) as zf:
        for name in sorted(entries):
            info = ZipInfo(PREFIX + name, date_time=(2026, 12, 30, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            zf.writestr(info, entries[name], ZIP_DEFLATED, compresslevel=9)
    TARGET.write_bytes(output.getvalue())
    verify(TARGET)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="verify the adjacent archive without rebuilding it or using Git")
    args = parser.parse_args()
    if args.check:
        verify(TARGET)
    else:
        build()
