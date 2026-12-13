"""Typeset the companion from this file, then verify the PDF and source references."""
import argparse
from hashlib import sha256
from io import BytesIO
import os
from pathlib import Path
import re
import subprocess
from zipfile import ZipFile

from pypdf import PdfReader
from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "output/pdf/one-step.pdf"
# Layout and checks adapted from TLCA 11 at d092257, MIT, copyright 2026 Marcus Henglein.
LOCAL = "https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/main/"
TLCA = "https://tlca.di.unito.it/opltlca/problem8.pdf"
CMU = "https://ndownloader.figshare.com/files/11909192#page="
KOVR = "https://www.cs.vu.nl/~femke/ps/jpj60.pdf#page=16"
SEP = "https://plato.stanford.edu/archives/sum2024/entries/lambda-calculus/recursive-functions.html"
TRI = "https://csetzer.github.io/articles/constrmath.pdf#page=34"
FONT_URL = "https://github.com/dejavu-fonts/dejavu-fonts/releases/download/version_2_37/dejavu-fonts-ttf-2.37.zip"
FONT_HASH = "7576310b219e04159d35ff61dd4a4ec4cdba4f35c00e002a136f00e96a908b0a"
W, H = A4
L, R = 49, W - 49
INK, SEA, GREY, FAINT, TINT = map(HexColor, ["#172943", "#006960", "#40576A", "#BFCFD3", "#EEF6F4"])
TITLE = "One step at a time"


def fonts(archive):
    data = archive.read_bytes() if archive else subprocess.check_output(
        ["curl", "--proto", "=https", "-fsSL", "--retry", "3", FONT_URL])
    if sha256(data).hexdigest() != FONT_HASH:
        raise ValueError("Unexpected font archive")
    with ZipFile(BytesIO(data)) as z:
        for short, name in [("Sans", "Sans"), ("Bold", "Sans-Bold"),
                            ("Text", "Serif"), ("Title", "Serif-Bold")]:
            font = BytesIO(z.read("dejavu-fonts-ttf-2.37/ttf/DejaVu" + name + ".ttf"))
            pdfmetrics.registerFont(TTFont(short, font))


def width(t, font, size):
    return pdfmetrics.stringWidth(t, font, size)


class Page:
    def __init__(self, pdf, number, topic, title, links):
        self.pdf, self.number, self.links = pdf, number, links
        self.put(L, 39, "TLCA   /   8      •      LAMBDA CALCULUS", "Bold", 9, SEA)
        self.put(R, 39, topic.upper(), "Bold", 9, GREY, "right")
        self.rule(51)
        self.put(L, 87, title, "Title", 22.2)
        self.y = 111

    def rule(self, y):
        self.pdf.setStrokeColor(FAINT)
        self.pdf.setLineWidth(0.65)
        self.pdf.line(L, H-y, R, H-y)

    def put(self, x, y, text, font, size, color=INK, align="left", url=None):
        missing = [c for c in text if ord(c) not in pdfmetrics.getFont(font).face.charWidths]
        if missing:
            raise ValueError(f"Missing {font} glyphs {missing}")
        w = width(text, font, size)
        x -= {"left": 0, "center": w/2, "right": w}[align]
        if x < L-.1 or x+w > R+.1 or y > H-20:
            raise ValueError(f"Outside text area {x:.1f} to {x+w:.1f} at {y}: {text}")
        self.pdf.setFont(font, size)
        self.pdf.setFillColor(color)
        self.pdf.drawString(x, H-y, text)
        if url:
            self.pdf.linkURL(url, (x-1, H-y-3, x+w+1, H-y+size), thickness=0)
            self.links.append(url)

    def para(self, body, *, lead=False):
        font, size, line = ("Sans", 12.25, 17.4) if lead else ("Text", 10.8, 15.2) if self.number in (3, 4) else ("Text", 11.15, 16.1)
        row = ""
        for word in body.split():
            added = (row + " " + word).strip()
            if width(added, font, size) > R-L:
                self.put(L, self.y, row, font, size)
                self.y += line
                row = word
            else:
                row = added
        self.put(L, self.y, row, font, size)
        self.y += line + 8

    def heading(self, title):
        self.y += 4
        self.put(L, self.y, title, "Bold", 12.2, SEA)
        self.y += 20

    def math(self, *lines, highlight=False):
        if highlight:
            self.pdf.setFillColor(TINT)
            self.pdf.rect(L, H-self.y-20*len(lines)+2, R-L, 20*len(lines)+16, fill=1, stroke=0)
            self.y += 4
        for line in lines:
            self.put(W/2, self.y, line, "Sans", 13.2, SEA if highlight else INK, "center")
            self.y += 20
        self.y += 14 if highlight else 6

    def finish(self, rows):
        print(f"Page {self.number} ends at {self.y:.0f} pt")
        if self.y > 741:
            raise ValueError("Text too close to source notes")
        self.rule(744)
        for i, (kind, refs) in enumerate(rows):
            y, x = 763 + i*17, L + 64
            self.put(L, y, kind, "Bold", 8.7, GREY)
            for label, target in refs:
                self.put(x, y, label, "Sans", 9.15, SEA, url=target)
                x += width(label, "Sans", 9.15) + 16
        self.put(L, 811, "13 December 2026     /     TLCA 8 project     /     AI-assisted research draft", "Sans", 8.6, GREY)
        self.put(R, 811, f"{self.number}   /   4", "Bold", 9, INK, "right")
        self.pdf.showPage()


def declaration(module, name):
    path = "formal/FrontierResearch/" + module + ".lean"
    pattern = re.compile(r"^(?:def|theorem) " + re.escape(name) + r"(?=\s)")
    hits = [i for i, line in enumerate((ROOT / path).read_text().splitlines(), 1)
            if pattern.match(line)]
    if len(hits) != 1:
        raise ValueError("Missing or ambiguous declaration " + name)
    base = LOCAL.removesuffix("main/") + "afd7ad4450583b580cc319b2954dcd26fa372592/"
    return base + path + "#L" + str(hits[0])


def compose():
    stream, links = BytesIO(), []
    pdf = canvas.Canvas(stream, pagesize=A4, invariant=1)
    pdf.setTitle(TITLE)
    pdf.setAuthor("TLCA 8 project")
    claim = LOCAL + "research/claims/C00"
    p = Page(pdf, 1, "The four results", TITLE, links)
    p.para("Can a function see only the current term, contract one redex and still catch up with every other reduction? Yes. Fix finitely many choices at a time and check that each leaves a route to one specific set.", lead=True)
    p.heading("Theorem   /   All four results transfer")
    p.para("We transfer Statman’s weak combinator results to full β on finite untyped λ-terms modulo renaming of bound variables. Write → for one β-contraction anywhere, →* for zero or more and ↔ for one contraction or expansion. Terms are convertible if a finite ↔ path connects them. D(t) consists of all u with t →* u. Effective means total recursive on syntax codes.")
    p.para("1. A computable A contracts once on every reducible x and fixes normal forms. For every x →* y, some iterate of A on x belongs to D(y).")
    p.para("2. A computable C takes one ↔ step. From convertible x and y, its two orbits meet at a term in D(x) ∩ D(y). The iteration counts can differ.")
    p.para("3. A computable E takes one ↔ step. Each conversion class has a seed whose forward E-orbit covers that class. No seed finder is assumed.")
    p.para("4. No total computable H on pairs selects a member of D(x) ∩ D(y) whenever x and y are convertible. Even closed inputs suffice.")
    p.heading("A step that loses the way")
    p.math("I = λx.x       Ω = (λx.x x)(λx.x x)       M = Ω (I I)", "M → M        or        M → Ω I", highlight=True)
    p.para("The first choice repeats forever because the screen is unchanged. The only reduct of Ω I is Ω I itself. The second choice is therefore forced for any cofinal A. Page 2 gives a finite test excluding exactly this kind of lost opportunity.")
    p.para("We follow Statman’s 1996 report, §§1–5. Strategy 2 above allows expansions. A one-step reduction-only Church-Rosser strategy is a separate question. The positive constructions work on open terms and also within the closed terms. Each call rebuilds its finite table from scratch. No computation bound is claimed.")
    p.para("Lean checks the first result and its executable selector. The other three proofs are mathematical arguments in this draft.")
    p.finish([("Question", [("TLCA 8", TLCA), ("Statman, definitions", CMU+"3"), ("Conversion condition", CMU+"10")]),
              ("Context", [("Klop, van Oostrom and van Raamsdonk, §§6–7", KOVR), ("Source guide", LOCAL+"sources/README.md")])])

    p = Page(pdf, 2, "Proof of 1", "Keeping a route open", links)
    p.para("Write ⇒ for parallel β and x* for the complete development of x, contracting its original redexes in parallel. We use Takahashi’s triangle property. If x ⇒ y then y ⇒ x*. One step is parallel and parallel steps are finite reductions. Thus two parallel steps from x join in one parallel step each. Projecting across a finite reduction gives")
    p.math("u ⇒ v,    u →* w     imply     v →* q    and    w ⇒ q ⇒ w*.", highlight=True)
    p.heading("A finite certificate")
    p.para("Fix one legal step at each of finitely many terms. Let R allow only that step there and all β-steps elsewhere. Require an R-path from each assigned u into D(u*). Two finite paths ending together certify each requirement.")
    p.para("This works at every u. Follow u →* u* to the first assigned w, if any. Project u ⇒ u* along the prefix. Then u* →* q ⇒ w*, so the certificate at w finishes. With no assigned vertex the original path works.")
    p.para("Now for every u →* t an R-path from u reaches D(t). Induct on the reduction. Zero steps suffice initially. For a last step v → t, induction reaches w with v →* w. Project v ⇒ t to get t →* q ⇒ w*. Use the preceding paragraph at w.")
    p.heading("One permanent route for each input x")
    p.para("Choose a shortest R-path from x into D(x*). If nonempty, fix all its edges. No vertex repeats. From its end z no reduction can revisit an earlier vertex, since D(x*) is closed under reduction and this was the first entry.")
    p.para("For every u, including every new key, take the old R-path into D(u*). Stop at the first newly assigned key, possibly u itself. If interrupted, take the fixed suffix to z. Since u →* z, confluence joins z and u* at some t. The preceding induction gives an old R-path from z into D(t). It cannot encounter a new choice, so it still works.")
    p.para("If x* →* x, the empty path suffices. Assign any legal step at x if needed. An old route from u hitting x already succeeded there, since projection gives u* →* q ⇒ x* →* x.")
    p.para("Process terms by code. Enumerate finite extensions and path witnesses jointly by increasing total code length. Check every edge, table agreement, certificates at all keys, assignment at reducible x and a fixed path from x into D(x*) with a witness from x*. Each check is finite. Existence above ensures termination without testing minimality. In the limit every u has its fixed path, so the same induction gives cofinality.")
    p.finish([("Proof", [("Finite extension", claim+"2.md"), ("Parallel reduction", TRI)]),
              ("Prior work", [("Statman, algorithm A", CMU+"4")]),
              ("Lean", [("Selector", declaration("Strategy","A")), ("One step", declaration("Strategy","oneStep")),
                        ("Cofinality", declaration("Strategy","cofinal")), ("Extension", declaration("Cofinal","extend")),
                        ("Triangle", declaration("Triangle","par_star"))])])

    p = Page(pdf, 3, "Proofs of 3 and 2", "Connecting two orbits", links)
    p.para("Enumerate finite conversions fairly, including each reflexive one. Order terms by injective codes with decidable decoding. Break all ties by code. At the request for x and y, fix both successors if still missing. Replay through the reflexive request to compute a term’s successor. Never change a fixed edge.")
    p.heading("Fresh paths")
    p.para("For distinct endpoints a,b remove loops from a known conversion and wrap each term t in W(t) = (λu.t) L with u fresh. Expand a to W(a), follow the wrapped conversion and contract W(b) to b. Each edge is one conversion. Try longer closed normal forms L until all wrappers have larger codes than all terms in use. Each wrapper varies injectively with L. Only to close a certified cycle below may we expand and immediately return.")
    p.heading("Enumeration")
    p.para("Keep disjoint finite simple chains headed by their least codes. Insert missing endpoints as singletons. Join only distinct chains, from the smaller head’s tail to the other head. The given conversion and chain edges supply the path. Fresh interiors preserve disjointness and the least head. Append a fresh larger wrapper to the combined or already shared chain. Only free tails acquire successors. Both inputs now have one. The least term of a class always heads its chain once present. Every other member, including any wrapper, joins it by its request with the least term.")
    p.heading("Meeting at a common reduct")
    p.para("Use a separate table. Follow each input to a cycle or an unassigned tip. Each cycle must contain the least member c of a finite nonempty set S closed under β-steps, with all members mutually reachable by β-reduction. Two such sets in one class coincide. Confluence makes them intersect, then mutual reachability gives equality. Every term in the class, even a fresh wrapper, reduces to c. Join it with c by confluence. The join is in S by closure and reduces back to c. If either orbit cycles, connect any free tip to c by a fresh path. Both orbits visit c.")
    p.para("Otherwise find a common reduct d by confluence and search from d for an unassigned z. Stop at the first one or when all reachable terms have been visited. This terminates since only finitely many terms are assigned. If z is free, connect each distinct tip other than z to z by fresh paths. This merges paths without a cycle. Append a fresh expansion at z if it still needs a successor as an input.")
    p.para("If exhausted, take a terminal strongly connected component S of this finite graph and put z = c. Any cycle in the class already contains z. If z leads to a free tip, connect that tip back to z by a fresh path, certifying the new cycle by S. Recompute and connect remaining tips to z. Only free vertices get edges. Both orbits visit z in D(d).")
    p.finish([("Proofs", [("Enumeration", claim+"4.md"), ("Church-Rosser conversion", claim+"3.md")]),
              ("Prior work", [("Statman, §§4–5", CMU+"8")])])

    p = Page(pdf, 4, "Proof of 4", "A bound that defeats the selector", links)
    p.para("Statman uses a growing tail. Here a variable at the head lets us count how much of that tail any proposed answer must expose.", lead=True)
    p.math("D = λx.a (x x)       N = D D       N → a N → a (a N) → …", highlight=True)
    p.para("Write aᵏ t for k nested applications of a to t. Since D is normal, the reducts of N are exactly the terms aᵏ N. Suppose closed U reduces to the Church numeral for n, written [n] = λf.λx.fⁿ x. We claim")
    p.math("U a N →* aᵏ N       implies       k ≥ n.")
    p.heading("Why another reduction order cannot save space")
    p.para("Mark the argument N as a box. A step inside it changes aʲ N to aʲ⁺¹ N. Other steps copy, erase or move whole boxes. No box can supply the abstraction of a redex across its boundary. Avoid capture of a and replace all boxes by a fresh variable b. Inside steps disappear. For an outside step, replacement commutes with substitution by induction on the body, since b is fresh and never bound. Thus the projected path starts at U a b.")
    p.para("At least one box survives. With no boxes the projection would be exactly aᵏ N, which lacks b regardless of where its N came from. Yet U a b reduces to the normal form aⁿ b. Confluence would force the result to reduce to that form, introducing a fresh free variable. In aᵏ N every subterm of shape aʲ N is a suffix on the same spine. Disjoint boxes therefore leave just one. Replacing it gives a normal form aⁱ b with i ≤ k. Uniqueness gives i = n.")
    p.heading("Diagonalization on closed inputs")
    p.para("Decode e as a closed term Tₑ, using I for invalid codes. Take B = λa.N and Mₑ = λa.(Tₑ [e]) a N. A total computable selector H would make the following function total recursive, even on inputs that do not convert.")
    p.math("f(e) = 1 + the syntax size of H(Mₑ, B)")
    p.para("Choose a closed term representing f on Church numerals and let e be its code. Then Tₑ [e] reduces to [n] for n = f(e). Both inputs reduce to λa.aⁿ N. Every step preserves the outer binder. Removing it from a common reduct leaves aᵏ N reached from (Tₑ [e]) a N. Thus k ≥ n, and the syntax tree has at least n application nodes. But H returns one of size n − 1, a contradiction.")
    p.para("On promised convertible inputs a search of both reduction trees does halt. Totality on all pairs is the decisive extra requirement.")
    p.finish([("Proof", [("Box projection and diagonal", claim+"5.md"), ("Numerical representation", SEP)]),
              ("Prior work", [("Statman, §3", CMU+"7")])])
    pdf.save()
    return stream.getvalue(), links


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check", action="store_true", help="Compare to the committed PDF without writing")
    cli.add_argument("--fonts", type=Path, help="Use a local copy of the pinned DejaVu 2.37 zip")
    args = cli.parse_args()
    os.environ["SOURCE_DATE_EPOCH"] = "1797120000"  # 2026-12-13, UTC
    fonts(args.fonts)
    data, links = compose()
    reader = PdfReader(BytesIO(data), strict=True)
    if len(reader.pages) != 4:
        raise ValueError("Expected exactly four pages")
    actual = []
    for page, key in zip(reader.pages, [TITLE, "certificate", "chains", "numeral"], strict=True):
        text = page.extract_text()
        if key not in text or "\ufffd" in text or len(text) < 900:
            raise ValueError(f"Text check failed for {key}")
        for ref in page["/Annots"]:
            obj = ref.get_object()
            uri = obj["/A"]["/URI"]
            if not uri.startswith((LOCAL.removesuffix("main/"), CMU, KOVR, TLCA, SEP, TRI)):
                raise ValueError(f"Unexpected link {uri}")
            actual.append(uri)
    if actual != links or len(links) < 19:
        raise ValueError("Missing or reordered PDF references")
    if args.check:
        if data != OUT.read_bytes():
            raise SystemExit("PDF differs. Rebuild with python3 paper/build.py")
    else:
        OUT.parent.mkdir(parents=True, exist_ok=True)
        OUT.write_bytes(data)
    print(f"PASS  4 pages, {len(links)} links, SHA-256 {sha256(data).hexdigest()}")


if __name__ == "__main__":
    main()
