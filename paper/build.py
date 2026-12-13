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
    path = "formal/FrontierResearch" + ("/" + module if module else "") + ".lean"
    pattern = re.compile(r"^(?:def|theorem) " + re.escape(name) + r"(?=\s)")
    hits = [i for i, line in enumerate((ROOT / path).read_text().splitlines(), 1)
            if pattern.match(line)]
    if len(hits) != 1:
        raise ValueError("Missing or ambiguous declaration " + name)
    base = LOCAL.removesuffix("main/") + "70ce1e48a663bd2157737add945fba1f14c28f79/"
    return base + path + "#L" + str(hits[0])


def compose():
    stream, links = BytesIO(), []
    pdf = canvas.Canvas(stream, pagesize=A4, invariant=1)
    pdf.setTitle(TITLE)
    pdf.setAuthor("TLCA 8 project")
    claim = LOCAL + "research/claims/C00"
    p = Page(pdf, 1, "The four results", TITLE, links)
    p.para("A single choice can lose a reduction forever. Let I = λx.x. In the term M below, contracting the left redex recreates M.", lead=True)
    p.math("Ω = (λx.x x)(λx.x x)          M = Ω (I I)", "M → M          or          M → Ω I", highlight=True)
    p.para("A strategy sees only its current term. Choosing the loop once means choosing it forever. Yet Ω I has no reduct except itself. To catch up with this alternative the strategy must choose the right redex. How can it make safe choices on every input?")
    p.heading("Theorem   /   All four results transfer")
    p.para("For finite untyped λ-terms up to renaming of bound variables, write → for one β-contraction anywhere, →* for zero or more, and ↔ for one contraction or expansion. A finite ↔ path gives conversion. Write D(x) for all reducts of x, including x. We use total recursive functions on syntax codes. Iteration starts at zero.")
    p.para("1. A computable A contracts once on reducible x and fixes normal forms. For every y in D(x), some iterate of A on x belongs to D(y).")
    p.para("2. A computable C takes one ↔ step. For convertible x and y, some m, n and z satisfy Cᵐ(x) = z = Cⁿ(y) and z belongs to D(x) ∩ D(y). Counts may differ. The same C works for any nonempty finite family.")
    p.para("3. A computable E takes one ↔ step. Each class contains a seed s whose orbit visits every member. No total recursive function can select such a seed from a class member.")
    p.para("4. No computable H defined on all pairs returns a common reduct whenever one exists. For one fixed closed B and a varying closed input, no total algorithm bounds the size of the smallest common reduct. For C, both indices of every successful meeting can exceed any proposed computable deadline.")
    p.heading("Scope and verification")
    p.para("These are Statman’s step conditions from the 1996 report. In 2, expansion is allowed. Each strategy sees just the current term. We include open terms. An expansion can introduce a free variable, as in I ↔ (λu.I) v. There are also versions preserving closedness.")
    p.para("Lean verifies all four statements in the same numerical program model. The appendix gives the coding, search proofs and the two further impossibility results.")
    p.finish([("Question", [("TLCA 8", TLCA), ("Statman, definitions", CMU+"3"), ("Conversion condition", CMU+"10")]),
              ("Context", [("Klop, van Oostrom and van Raamsdonk, §§6–7", KOVR), ("Source guide", LOCAL+"sources/README.md")]),
              ("Proof", [("All four in Lean", declaration("","tlcaEight")), ("Programs", declaration("Positive","effectiveStrategies")), ("Technical appendix", LOCAL+"research/appendix.md")])])

    p = Page(pdf, 2, "Proof of 1", "One target per term", links)
    p.para("Write x ⇒ y for parallel β and x* for the complete development of the original redexes of x. Each β-step is parallel and each parallel step is a finite reduction. Takahashi’s triangle says that x ⇒ y implies y ⇒ x*. This gives confluence by the diamond property. It also gives the projection rule")
    p.math("u ⇒ v      and      u →* w       imply       v →* w*.", highlight=True)
    p.para("For w = u use the triangle. For each step s → t, two triangles give s* ⇒ t*. This extends the result along the path.")
    p.para("It suffices to reach D(x*) from each x. Suppose v reduces to an iterate w of x and v → t. Projection gives t →* w*. Continue the orbit from w into D(w*). Induct from v = x. Conversely, cofinality includes the target x* because x →* x*.")
    p.heading("A finite table of choices")
    p.para("Fix one contraction at finitely many terms. Let R allow only that step there, and all contractions elsewhere. Require an R-path from each assigned u into D(u*). Two paths with the same end certify each requirement.")
    p.para("Every u now has such a path. Follow u →* u* to the first assigned w, if any. Project u ⇒ u* along the prefix to get u* →* w*. Finish by the certificate at w. The same induction as above, concatenating R-paths, reaches D(t) from u for every u →* t.")
    p.heading("Make a route permanent")
    p.para("Choose a shortest R-path from x into D(x*). If nonempty, fix its edges. No vertex repeats. Only the last vertex z belongs to D(x*). Thus all new keys lie outside D(x*), and no reduct of z can be a new key.")
    p.para("We must retain a route into D(u*) for every u, even a new key. Follow the old route until it ends or hits the first new key. In the latter case take the fixed suffix to z. Since u →* z, confluence joins z and u* at some t. From z the preceding induction gives an old R-path into D(t). It avoids every new key, so it still works.")
    p.para("If x* →* x, the empty path suffices. Assign any legal step at x if needed. An old path from u hitting x already succeeded there, since projection gives u* →* x* →* x.")
    p.para("Shortest paths prove existence only. Process terms in order. Search finite tables and paths until one preserves old choices, certifies every key, assigns reducible x and fixes a route into D(x*). Check each edge. Replay through x to compute A(x). All fixed paths persist.")
    p.finish([("Proof", [("Finite extension", claim+"2.md"), ("Parallel reduction", TRI)]),
              ("Prior work", [("Statman, algorithm A", CMU+"4")]),
              ("Lean", [("One target", declaration("Strengthening","oneTarget")), ("One step", declaration("Strategy","oneStep")),
                        ("Cofinality", declaration("Strategy","cofinal")), ("Extension", declaration("Cofinal","extend")),
                        ("Triangle", declaration("Triangle","par_star"))])])

    p = Page(pdf, 3, "Proofs of 3 and 2", "From enumeration to joining", links)
    p.para("Use de Bruijn terms and bijective tree codes. Schedule witnessed conversions x,y fairly, including x,x. Keep disjoint finite simple chains headed by their least codes. A missing endpoint starts as a singleton. Only free tails acquire successors.")
    p.heading("Join two chains without touching a third")
    p.para("For distinct chains, connect the tail a of the smaller head to the other head b. The chains and the request give a conversion from a to b. Remove loops. Wrap each term t of this path in W(t) = (λu.t) L, with u fresh. Go from a to W(a), follow the wrapped path, then contract W(b) to b. Choose L anew each time, adding lambdas to I until every wrapper has higher code than all terms in use. The wrappers are distinct and their codes unbounded.")
    p.para("This preserves disjointness and the least head. Append a fresh larger wrapper to the resulting tail, even if the endpoints already shared a chain. Thus both endpoints have successors. To compute E(x), replay through the stage containing x,x. The empty walk certifies that request. Take the assigned successor.")
    p.para("The least term s of a class heads its chain once present. Every member y joins this chain at the latest when the request s,y is served. Only s can head the resulting chain. Thus E visits y from s. Starting further along this orbit omits at most a finite prefix.")
    p.heading("How to meet at a reduct")
    p.para("A center c has a finite set S containing c, closed under every contraction, whose members all reduce to c and have code at least that of c. Every term convertible to c reduces to c. Indeed, their common reduct lies in S and reduces back to c. Two centers in one class reduce to each other, so their codes agree by closure and minimality.")
    p.para("If D(d) is finite, choose t there minimizing the size of D(t). For each v in D(t), the subset D(v) equals D(t). Its least member is a center.")
    p.para("At x test all immediate reducts for center certificates up to stage #x. Enumerate finite sets and return paths by depth, checking closure by listing all contractions. Every certificate is visible at all sufficiently late stages. C takes the first certified step, else E(x).")
    p.para("If c is a center, infinitely many wrappers W(c) contract to it. Choose one beyond both omitted prefixes and the certificate threshold. Both E-orbits visit it. By then C redirects to c by uniqueness. Without a center C follows E. For any common reduct d, D(d) is then infinite. A member outside both omitted prefixes is visited by both orbits.")
    p.para("For a finite family, join the meeting point with the next input and concatenate paths. For closed inputs use closed conversions. Confluence supplies one through a common reduct, contraction preserves closedness and the wrappers stay closed.")
    p.finish([("Proofs", [("Enumeration", claim+"4.md"), ("Center certificates", LOCAL+"research/approaches/A004.md")]),
              ("Prior work", [("Statman, §§4–5", CMU+"8")]),
              ("Lean", [("Chains", declaration("Chains","extend")), ("Lookup", declaration("Chains","assigned")),
                        ("Common reduct", declaration("Joining","churchRosser")), ("Families", declaration("Strengthening","finiteMeeting")), ("Closed", declaration("Closed","meeting"))])])

    p = Page(pdf, 4, "Proof of 4", "No computable size bound", links)
    p.para("Fix the right input B = λa.N. We adapt Statman’s growing tail.", lead=True)
    p.math("D = λx.a (x x)       N = D D       N → a N → a (a N) → …", highlight=True)
    p.para("D is normal, so N has exactly the reducts aᵏ N for k ≥ 0. Write [n] = λf.λx.fⁿ x. For any U and distinct variables a and b, the box lemma says")
    p.math("U a b →* aⁿ b    and    U a N →* aᵏ N     imply     k ≥ n.")
    p.heading("Changing reduction order cannot save space")
    p.para("Box the last N in U a N. The box grows with it. Replace each whole box by b. The same result a N projects to b on the left and a b on the right.")
    p.math("[0] a ⟨N⟩ →* ⟨N⟩ → ⟨a N⟩         [1] a ⟨N⟩ →* a ⟨N⟩")
    p.para("A box contains aʲ N, always an application. It cannot supply a λ across its boundary. An inside step increases j and projects to equality. Outside steps copy, move or erase whole boxes. Avoid capture of a and b. By induction on the body, projection commutes with substitution. Each outside step thus projects to a β-step.")
    p.para("Thus U a b reduces to the projection and to the normal form aⁿ b. If no box survives, the projection is aᵏ N, whose reducts all lack b. This contradicts confluence. In aᵏ N all occurrences of aʲ N are nested suffixes. Exactly one disjoint box survives. Replacing it gives a normal form aⁱ b with i ≤ k. Confluence forces n = i ≤ k.")
    p.heading("The diagonal input")
    p.para("Count one node per variable, application or λ. Tree codes give size(t) ≤ #t + 1. To build q(e) = #X, insert e for the code of R and form [e] by iteration.")
    p.math("X = λa.(R [e]) a N          where e = #R")
    p.para("Suppose a total recursive f bounds the minimum size of a common reduct with B on closed joinable inputs. Define g(e) = f(q(e)). Take a closed program R computing g and put e = #R. Then X is closed and R [e] →* [g(e)].")
    p.para("Put U = R [e]. Then U a b →* aᵍ⁽ᵉ⁾ b and both inputs reduce to λa.aᵍ⁽ᵉ⁾ N. Every common reduct is λa.aᵏ N since it comes from B. Under the binder U a N →* aᵏ N. Hence k ≥ g(e). The binder makes the size exceed g(e) = f(#X), a contradiction.")
    p.para("A selector bounds size by its output code plus one. Path search may diverge elsewhere.")
    p.para("Lean builds R by composition and self-application for recursion and search. Induction on a successful run gives the output numeral.")
    p.finish([("Proof", [("Diagonal", claim+"5.md"), ("Compiler", claim+"8.md"), ("Tree codes", claim+"9.md")]),
              ("Sources", [("Statman, §3", CMU+"7"), ("Church representation", SEP)]),
              ("Lean", [("Projection", declaration("Boxes","simPath")), ("Box bound", declaration("Boxes","bound")), ("Translation", declaration("RecursiveCompiler","representTotal")),
                        ("Size bound", declaration("TreeCode","noBound")), ("Selector", declaration("TreeCode","noSelector"))])])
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
