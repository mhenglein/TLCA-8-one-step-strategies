import FrontierResearch.BlockProbe

/-! Numerical realizations of the positive tests on periodic points
and of the consecutive-block certificates. -/
namespace FrontierResearch.Block
open Beta Strategy Cofinal Protect Tail Eff Enumeration Strict
open StrictSchedule (either)
open Ray (stage targets)
variable {b : Warning} (d : Detector b)
  {δ : Type} {a n k : δ → Nat} {u v t z : δ → Tm} {p : δ → Table Tm}

theorem periodCode (hu : C a u) (hn : C a n) :
    C a (fun i => (periodTest (u i)).test (n i)) := by
  apply (Covered.nums hn).any (g := fun i j => decide (stage (u i) (j+1) = u i))
  exact (C.orbit syntaxOps.star (hu.carry _) (C.arg a Nat).succ).eq (hu.carry _)

theorem flagCode (hu : C a u) (hv : C a v) (hn : C a n) :
    C a (fun i => (flagTest d (u i) (v i)).test (n i)) := by
  have x := C.arg a Tm
  have y := C.arg (extra a Tm) Tm
  have r := (hn.carry Tm).carry Tm
  have l := (reachCode dev Covered.termsCover (hu.carry _) x (hn.carry _)).carry Tm
  have m := reachCode dev Covered.termsCover ((hv.carry _).carry _) y r
  let pair (i : δ) (j w : Tm) :=
    (paths syntaxCover G.Edge (u i) j).test (n i) && ((paths syntaxCover G.Edge (v i) w).test (n i) &&
    ((periodTest j).test (n i) && ((periodTest w).test (n i) && (d.check j w).test (n i))))
  apply (Covered.termsCover hn).any (g := fun i j => (syntaxCover.atDepth (n i)).any (pair i j))
  apply (Covered.termsCover (hn.carry _)).any (g := fun z => pair z.1 z.2)
  exact l.and (m.and ((periodCode (x.carry _) r).and
    ((periodCode y r).and (d.code (x.carry _) y r))))

theorem stretchCode (hp : C a p) (hu : C a u) (hv : C a v) (hk : C a k) (hn : C a n) :
    C a (fun i => (stretch (p i) (u i) (v i) (k i)).test (n i)) := by
  apply hk.succ.range.all (g := fun i j =>
    (paths syntaxCover (G.Allows (p i)) (u i) (stage (v i) (k i+j))).test (n i))
  exact C.path Covered.termsCover (allowed (hp.carry Nat)) (hu.carry _)
    (C.orbit syntaxOps.star (hv.carry _) ((hk.carry _).add (C.arg a Nat))) (hn.carry _)

theorem strongCode (hp : C a p) (hu : C a u) (hn : C a n) :
    C a (fun i => (strongTest (p i) (u i)).test (n i)) := by
  apply (ballCode G dev hu hu.tmSize).all (g := fun i z =>
    (Covered.naturals.atDepth (n i)).any fun j =>
      (stretch (p i) (u i) z j).test (n i))
  apply (Covered.nums (hn.carry Tm)).any (g := fun t j =>
    (stretch (p t.1) (u t.1) t.2 j).test (n t.1))
  exact stretchCode ((hp.carry _).carry _) ((hu.carry _).carry _) ((C.arg a Tm).carry _)
    (C.arg _ Nat) ((hn.carry _).carry _)

theorem proofCode (hp : C a p) (hu : C a u) (ht : C a t) (hk : C a k) (hz : C a z)
    (hn : C a n) : C a (fun i => (proofAt (p i) (u i) (t i) (k i) (z i)).test (n i)) := by
  have h := (C.orbit syntaxOps.star ht hk.succ).eq ht
  have m := C.route Covered.termsCover hp hu hz hn
  have l := hk.succ.range.all (g := fun i j =>
    (paths syntaxCover (Fixed (p i)) (stage (t i) j) (z i)).test (n i))
    (C.route Covered.termsCover (hp.carry Nat) (C.orbit syntaxOps.star (ht.carry _) (C.arg a Nat))
      (hz.carry _) (hn.carry _))
  exact h.and (m.and l)

theorem campCode (hp : C a p) (hu : C a u) (hn : C a n) :
    C a (fun i => (campTest (p i) (u i)).test (n i)) := by
  let one (i : δ) t k z := (proofAt (p i) (u i) t k z).test (n i)
  apply (Covered.termsCover hn).any (g := fun i t => (Covered.naturals.atDepth (n i)).any
    fun k => (syntaxCover.atDepth (n i)).any (one i t k))
  apply (Covered.nums (hn.carry Tm)).any (g := fun i k =>
    (syntaxCover.atDepth (n i.1)).any (one i.1 i.2 k))
  apply (Covered.termsCover ((hn.carry Tm).carry Nat)).any (g := fun i => one i.1.1 i.1.2 i.2)
  exact proofCode (((hp.carry _).carry _).carry _) (((hu.carry _).carry _).carry _)
    (((C.arg a Tm).carry _).carry _) ((C.arg _ Nat).carry _) (C.arg _ Tm)
    (((hn.carry _).carry _).carry _)

end FrontierResearch.Block
