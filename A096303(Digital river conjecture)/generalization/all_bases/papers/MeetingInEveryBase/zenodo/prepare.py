"""Stage the four files for a private Zenodo draft, without network access."""

from __future__ import annotations

import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import sys
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent
DEST = HERE / "files"
STEM = "MeetingInEveryBase"
ZIP = STEM + "-companion.zip"
UPLOADS = (STEM + ".pdf", STEM + ".tex", ZIP, "LICENSE.md")


def stage() -> None:
    guide = (HERE / "Zenodo.md").read_text(encoding="utf-8")
    article = (SOURCE / (STEM + ".tex")).read_text(encoding="utf-8")
    title = re.search(r"pdftitle=\{([^}]+)\}", article)
    if not title or f"| Title | {title[1]} |" not in guide:
        raise ValueError("Check the preprint title against the deposit guide.")
    if not (SOURCE / ZIP).is_file():
        subprocess.run([sys.executable, "-B", "build_companion.py"], cwd=SOURCE, check=True)
    subprocess.run([sys.executable, "-B", "build_companion.py", "--check"], cwd=SOURCE, check=True)
    with ZipFile(SOURCE / ZIP) as archive:
        for name in UPLOADS:
            if name == ZIP:
                continue
            data = (SOURCE / name).read_bytes()
            if name.endswith((".md", ".tex")):
                data = data.replace(b"\r\n", b"\n")
            if archive.read(f"{STEM}/{name}") != data:
                raise ValueError(f"The supplement contains a different {name}.")

    DEST.mkdir(exist_ok=True)
    if DEST.is_symlink() or DEST.resolve().parent != HERE:
        raise ValueError("The staging directory must be local to this folder.")
    if set(p.name for p in DEST.iterdir()) - set(UPLOADS):
        raise ValueError("Additional files in the upload folder. Review them before staging.")
    for name in UPLOADS:
        src, dst = SOURCE / name, DEST / name
        if dst.is_symlink() or (dst.exists() and src.read_bytes() != dst.read_bytes()):
            raise ValueError(f"Review the previous copy of {name} before replacing it.")
        if not dst.exists():
            shutil.copyfile(src, dst)
        data = dst.read_bytes()
        if data != src.read_bytes():
            raise ValueError(f"Copy failed for {name}.")
        # The deposit UI displays MD5. The archive has a separate SHA-256 manifest.
        checksum = hashlib.md5(data, usedforsecurity=False).hexdigest()
        print(f"{name}: {len(data)} bytes, md5:{checksum}")
    print(f"Ready in {DEST}")


if __name__ == "__main__":
    stage()
