"""Build a reproducible Lean source archive after verification."""
from hashlib import sha256
from pathlib import Path
import sys
from subprocess import check_output
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from prepare_lean import SRC, HERE, original


def main():
    for f in ("Audit.lean","Check.lean","verify.py","README.md","LICENSE"):
        (SRC/f).write_bytes((HERE/"lean"/f).read_bytes().replace(b"\r\n", b"\n"))
    out = check_output([sys.executable,"-X","utf8","verify.py"],cwd=SRC).decode("utf-8")
    report = [line for line in out.splitlines() if "depends on axioms:" in line]
    if len(report)!=83:
        raise RuntimeError("Unexpected axiom report count")
    (SRC/"axioms.txt").write_bytes(("\n".join(report)+"\n").encode())
    files = sorted(SRC.glob("*.lean"))
    if len(files)!=22:
        raise RuntimeError("Review the list of Lean modules")
    for file in files:
        if file.name not in ("Check.lean","Audit.lean") and original(file.name)!=file.read_bytes():
            raise RuntimeError("Changed source file " + file.name)
    for f in ["verify.py","README.md","LICENSE","lakefile.toml","lake-manifest.json","lean-toolchain","axioms.txt"]:
        files.append(SRC/f)
    digest = "".join(sha256(f.read_bytes()).hexdigest()+"  "+f.name+"\n" for f in sorted(files))
    (SRC/"SHA256SUMS").write_bytes(digest.encode())
    files.append(SRC/"SHA256SUMS")
    archive = HERE.parent/"A096303-Lean.zip"
    with ZipFile(archive,"w",compression=ZIP_DEFLATED,compresslevel=9) as z:
        for f in sorted(files):
            info = ZipInfo(SRC.name+"/"+f.name,(2026,12,20,0,0,0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info,f.read_bytes(),compress_type=ZIP_DEFLATED,compresslevel=9)
    with ZipFile(archive) as z:
        if z.testzip() is not None:
            raise RuntimeError("Archive verification failed")
    print(f"{archive.name}: {len(files)} files, {len(report)} reports, {archive.stat().st_size} bytes")


if __name__=="__main__":
    main()
