import FrontierResearch.EndExtend

/-! A positive search for each finite certificate. Only the proof
of existence of an extension requires the escape hypothesis. -/
namespace FrontierResearch.Ends
open Beta Strategy Cofinal Protect Tail Block Eff Enumeration Strict
open StrictSchedule (either)
open Ray (stage targets)

variable {δ : Type} {a n k b : δ → Nat} {u v t : δ → Tm} {p : δ → Table Tm}

def anchorTest (p : Table Tm) (u : Tm) : Probe (Anchor p u) :=
  either (Ray.demandTest p u)
    (Probe.someOf (p := fun z => Block.Periodic z ∧ Route p u z) syntaxCover fun z =>
      (periodTest z).both (paths syntaxCover (G.Allows p) u z))

def together (p : Table Tm) (u v : Tm) : Probe (Share (G.Allows p) u v) :=
  Probe.someOf (p := fun z => Route p u z ∧ Route p v z) syntaxCover fun z =>
    (paths syntaxCover (G.Allows p) u z).both (paths syntaxCover (G.Allows p) v z)

def skipped (p : Table Tm) (u v : Tm) (k : Nat) :=
  Probe.every (p := fun i => Share (G.Allows p) u (stage v i)) (List.range k) fun i =>
    together p u (stage v i)

def land (p : Table Tm) (u v : Tm) (b k : Nat) :=
  either (Probe.check (stage v k ∈ ball G u b))
    (paths syntaxCover (G.Allows p) u (stage v k))

def jumpTest (p : Table Tm) (u : Tm) (b : Nat) (v : Tm) :
    Probe (Jump p u b (Share (G.Allows p) u) v) :=
  Probe.someOf (p := fun k => (∀ i ∈ List.range k, Share (G.Allows p) u (stage v i)) ∧
    (stage v k ∈ ball G u b ∨ Route p u (stage v k))) Covered.naturals fun k =>
    (skipped p u v k).both (land p u v b k)

def fromPoint (p : Table Tm) (u : Tm) (b : Nat) (t : Tm) :=
  (together p u t).both
    (Probe.every (p := Jump p u b (Share (G.Allows p) u)) (targets t) (jumpTest p u b))

def windowTest (p : Table Tm) (u : Tm) (b : Nat) :
    Probe (Window p u b (Share (G.Allows p) u)) :=
  Probe.every (p := fun t => Share (G.Allows p) u t ∧
    ∀ v ∈ targets t, Jump p u b (Share (G.Allows p) u) v) (ball G u b) (fromPoint p u b)

def keyTest (p : Table Tm) (u : Tm) : Probe (Key p u) :=
  (anchorTest p u).both (Probe.someOf (p := fun b => Window p u b (Share (G.Allows p) u))
    Covered.naturals (windowTest p u))

def test (p : Table Tm) : Probe (Ready p) :=
  Probe.every (p := fun e : Tm × Tm => Key p e.1) p fun e => keyTest p e.1

def rule (c : EscapeCondition) : StrictSchedule.Rule G where
  good := Ready
  skip _ := False
  check := test
  except _ := Probe.check False
  start := by simp [Ready]
  extend := by
    intro p x y h s a e
    obtain ⟨q,k,v,r⟩ := Ends.extend c h s a e
    exact ⟨q,k,v,.inl r⟩

theorem anchorCode (hp : C a p) (hu : C a u) (hn : C a n) :
    C a (fun i => (anchorTest (p i) (u i)).test (n i)) := by
  have z := C.arg a Tm
  have k := hn.carry Tm
  have h := (Covered.termsCover hn).any (g := fun i v =>
    (periodTest v).test (n i) && (paths syntaxCover (G.Allows (p i)) (u i) v).test (n i))
    ((periodCode z k).and (C.path Covered.termsCover (allowed (hp.carry _)) (hu.carry _) z k))
  exact (Ray.demandCode hp hu hn).or h

theorem togetherCode (hp : C a p) (hu : C a u) (hv : C a v) (hn : C a n) :
    C a (fun i => (together (p i) (u i) (v i)).test (n i)) := by
  apply (Covered.termsCover hn).any (g := fun i w =>
    (paths syntaxCover (G.Allows (p i)) (u i) w).test (n i) &&
    (paths syntaxCover (G.Allows (p i)) (v i) w).test (n i))
  have z := C.arg a Tm
  exact (C.path Covered.termsCover (allowed (hp.carry Tm)) (hu.carry _) z (hn.carry _)).and
    (C.path Covered.termsCover (allowed (hp.carry Tm)) (hv.carry _) z (hn.carry _))

theorem skippedCode (hp : C a p) (hu : C a u) (hv : C a v) (hk : C a k) (hn : C a n) :
    C a (fun i => (skipped (p i) (u i) (v i) (k i)).test (n i)) := by
  apply hk.range.all (g := fun i j => (together (p i) (u i) (stage (v i) j)).test (n i))
  exact togetherCode (hp.carry _) (hu.carry _)
    (C.orbit syntaxOps.star (hv.carry _) (C.arg a Nat)) (hn.carry _)

theorem landCode (hp : C a p) (hu : C a u) (hv : C a v) (hb : C a b)
    (hk : C a k) (hn : C a n) :
    C a (fun i => (land (p i) (u i) (v i) (b i) (k i)).test (n i)) := by
  have j := C.orbit syntaxOps.star hv hk
  exact (j.memL (ballCode G dev hu hb)).or (C.path Covered.termsCover (allowed hp) hu j hn)

end FrontierResearch.Ends
