"""Build and verify the articles and their standalone LaTeX source archive."""
import argparse
from hashlib import sha256
from io import BytesIO
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile, ZipInfo

from pypdf import PdfReader

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LOCAL = "https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/"
PAPERS = ("one-step", "contractions")
ARCHIVE = "output/latex/TLCA-8-sources.zip"


def sources():
    """Fixed timestamps, modes, order and uncompressed bytes make the ZIP portable."""
    files = [ROOT / "LICENSE", HERE / "README.md", HERE / "requirements.txt", HERE / "build.py"]
    for suffix in ("tex", "bib", "sty"):
        files.extend(HERE.glob(f"*.{suffix}"))
    data = BytesIO()
    with ZipFile(data, "w") as archive:
        for path in sorted(files):
            entry = ZipInfo(path.relative_to(ROOT).as_posix())
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, path.read_bytes())
    return data.getvalue()


def check_url(url):
    if not url.startswith("https://") or any(c.isspace() for c in url):
        raise ValueError(f"Invalid PDF link {url}")
    if not url.startswith(LOCAL):
        return
    revision, location = url[len(LOCAL):].split("/", 1)
    path, _, fragment = location.partition("#")
    if revision != "main" and not re.fullmatch("[0-9a-f]{40}", revision):
        raise ValueError(f"Bad repository reference {url}")
    if (ROOT / "formal").is_dir() and not (ROOT / path).is_file():
        raise ValueError(f"Missing repository target {path}")
    if path.endswith(".lean") and fragment:
        if revision == "main" or not re.fullmatch("L[1-9][0-9]*", fragment):
            raise ValueError(f"Expected a pinned Lean declaration in {url}")


def inspect(path):
    pdf = PdfReader(path, strict=True)
    if not pdf.metadata.title or pdf.metadata.author != "TLCA 8 project":
        raise ValueError(f"Missing title or unexpected author in {path.name}")
    destinations = pdf.named_destinations
    internal, external = 0, set()
    pages = []
    for number, page in enumerate(pdf.pages, 1):
        box = page.mediabox
        if abs(float(box.width) - 595.28) > 1 or abs(float(box.height) - 841.89) > 1:
            raise ValueError(f"Expected A4 in {path.name} on page {number}")
        text = page.extract_text().strip()
        pages.append(text)
        if len(text) <= len(str(number)) or "\ufffd" in text or "??" in text:
            raise ValueError(f"Check text in {path.name} on page {number}")
        for ref in page.get("/Annots", []):
            action = ref.get_object()["/A"]
            if action["/S"] == "/GoTo":
                if action["/D"] not in destinations:
                    raise ValueError(f"Missing destination {action['/D']}")
                internal += 1
            elif action["/S"] == "/URI":
                check_url(action["/URI"])
                external.add(action["/URI"])
            else:
                raise ValueError(f"Unexpected PDF action {action['/S']}")
    if "python3 paper/build.py --check" not in " ".join(" ".join(pages).split()):
        raise ValueError(f"Check the copyable build command in {path.name}")
    if not internal or not any(".lean#L" in url for url in external):
        raise ValueError(f"Missing references or Lean declaration links in {path.name}")
    print(f"{path.name} has {len(pdf.pages)} pages, {internal} internal links and "
          f"{len(external)} distinct URLs")


def build(name, directory):
    subprocess.run(
        ["tectonic", "--untrusted", "--keep-logs", "--keep-intermediates",
         "--outdir", directory, name + ".tex"],
        cwd=HERE, env={**os.environ, "SOURCE_DATE_EPOCH": "1797120000", "TZ": "UTC"},
        check=True, timeout=180,
    )
    for suffix in ("log", "blg"):
        log = (directory / f"{name}.{suffix}").read_text()
        for line in log.splitlines():
            if re.search(r"Overfull|Underfull|Missing character|Warning[: -]|^!", line):
                raise ValueError(f"{name}.{suffix} needs review: {line}")
    path = directory / f"{name}.pdf"
    inspect(path)
    return path.read_bytes()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Compare bytes without writing outputs")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="TLCA-8-paper-") as scratch:
        files = {f"output/pdf/{name}.pdf": build(name, Path(scratch)) for name in PAPERS}
    files[ARCHIVE] = sources()
    for filename, data in files.items():
        path = ROOT / filename
        if args.check:
            if not path.exists() or path.read_bytes() != data:
                raise SystemExit(f"{filename} differs. Rebuild with python3 paper/build.py")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        print(f"PASS {filename} SHA-256 {sha256(data).hexdigest()}")


if __name__ == "__main__":
    main()
