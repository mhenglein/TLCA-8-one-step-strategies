"""Compile both editable papers with Tectonic. Check the rendered PDFs before writing."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from pypdf import PdfReader

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
OUTPUT = ROOT / "output/pdf"
LOCAL = "https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/"
PAPERS = {
    "one-step": ("One step at a time", [10, 8, 8, 10]),
    "contractions": ("Can two contraction orbits always meet?", [9, 8, 9, 7, 8, 10, 11, 10, 11, 10, 10, 11, 12, 12, 12, 10, 12, 10]),
}


def check_link(url):
    if not url.startswith("https://") or any(c.isspace() for c in url):
        raise ValueError(f"Invalid PDF link {url}")
    if not url.startswith(LOCAL):
        return
    revision, path = url[len(LOCAL):].split("/", 1)
    path, _, fragment = path.partition("#")
    if revision != "main" and not re.fullmatch("[0-9a-f]{40}", revision):
        raise ValueError(f"Bad repository reference {url}")
    if not (ROOT / path).is_file():
        raise ValueError(f"Missing target {path}")
    if path.endswith(".lean"):
        if revision == "main" or not re.fullmatch("L[1-9][0-9]*", fragment):
            raise ValueError(f"Expected a pinned Lean declaration in {url}")


def build(name, directory):
    subprocess.run(
        ["tectonic", "--untrusted", "--keep-logs", "--outdir", directory, name + ".tex"],
        cwd=HERE, env={**os.environ, "SOURCE_DATE_EPOCH": "1797120000", "TZ": "UTC"},
        check=True, timeout=180,
    )
    log = (directory / f"{name}.log").read_text()
    for warning in ("Overfull", "Missing character", "undefined references"):
        if warning in log:
            raise ValueError(f"{name} has a typesetting problem: {warning}")
    path = directory / f"{name}.pdf"
    pdf = PdfReader(path, strict=True)
    title, counts = PAPERS[name]
    if len(pdf.pages) != len(counts) or pdf.metadata.title != title:
        raise ValueError(f"Unexpected pagination or title in {name}")
    for number, (page, count) in enumerate(zip(pdf.pages, counts, strict=True), 1):
        text = " ".join(page.extract_text().split())
        if not text.startswith("TLCA / 8") or len(text) < 900 or "\ufffd" in text:
            raise ValueError(f"{name} page {number} failed the text check")
        if not text.endswith(f"{number} / {len(counts)}"):
            raise ValueError(f"{name} page {number} has a missing or misplaced footer")
        links = page["/Annots"]
        if len(links) != count:
            raise ValueError(f"{name} page {number} has {len(links)} links, expected {count}")
        for ref in links:
            check_link(ref.get_object()["/A"]["/URI"])
    return path.read_bytes()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Compare bytes without updating PDFs")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="TLCA-8-paper-") as scratch:
        papers = {name: build(name, Path(scratch)) for name in PAPERS}
    for name, data in papers.items():
        path = OUTPUT / f"{name}.pdf"
        if args.check:
            if data != path.read_bytes():
                raise SystemExit(f"{name} differs. Rebuild with python3 paper/build.py")
        else:
            OUTPUT.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        counts = PAPERS[name][1]
        print(f"PASS {name}: {len(counts)} pages, {sum(counts)} links, SHA-256 {sha256(data).hexdigest()}")


if __name__ == "__main__":
    main()
