import FrontierResearch.BlockExtend

/-! All witnesses are finite. In particular, a warning only needs
a positive test. It need not halt when there is no warning. -/
namespace FrontierResearch.Block
open Beta Strategy Cofinal Protect Tail Eff Enumeration Strict
open StrictSchedule (either)
open Ray (stage targets)

structure Detector (b : Warning) where
  check : ∀ u v, Probe (b u v)
  code : ∀ {δ : Type} {a n : δ → Nat} {u v : δ → Tm}, C a u → C a v → C a n →
    C a (fun i => (check (u i) (v i)).test (n i))

def periodTest (t : Tm) : Probe (Periodic t) :=
  Probe.someOf (p := Period t) Covered.naturals fun k =>
    Probe.check (stage t (k+1) = t)

variable {b : Warning} (d : Detector b)

def flagTest (x y : Tm) : Probe (Flag b x y) :=
  Probe.someOf (p := fun u => ∃ v, G.Red x u ∧ G.Red y v ∧
    Periodic u ∧ Periodic v ∧ b u v) syntaxCover fun u =>
    Probe.someOf (p := fun v => G.Red x u ∧ G.Red y v ∧
      Periodic u ∧ Periodic v ∧ b u v) syntaxCover fun v =>
      (paths syntaxCover G.Edge x u).both ((paths syntaxCover G.Edge y v).both
        ((periodTest u).both ((periodTest v).both (d.check u v))))

def stretch (p : Table Tm) (x y : Tm) (k : Nat) :=
  Probe.every (p := fun i => Route p x (stage y (k+i))) (List.range (k+1)) fun i =>
    paths syntaxCover (G.Allows p) x (stage y (k+i))

def strongTest (p : Table Tm) (x : Tm) : Probe (Strong p x) :=
  Probe.every (p := fun y => ∃ n, ∀ i ∈ List.range (n+1), Route p x (stage y (n+i)))
    (targets x) fun y =>
    Probe.someOf (p := fun n => ∀ i ∈ List.range (n+1), Route p x (stage y (n+i)))
      Covered.naturals (stretch p x y)

def visits (p : Table Tm) (t z : Tm) (k : Nat) :=
  Probe.every (p := fun i => Path (Fixed p) (stage t i) z) (List.range (k+1)) fun i =>
    paths syntaxCover (Fixed p) (stage t i) z

def proofAt (p : Table Tm) (u t : Tm) (k : Nat) (z : Tm) :=
  (Probe.check (stage t (k+1) = t)).both
    ((paths syntaxCover (Fixed p) u z).both (visits p t z k))

def campTest (p : Table Tm) (u : Tm) : Probe (Camp p u) :=
  let atZ (t : Tm) (k : Nat) (z : Tm) :=
    Period t k ∧ Path (Fixed p) u z ∧ ∀ i ∈ List.range (k+1), Path (Fixed p) (stage t i) z
  Probe.someOf (p := fun t => ∃ k z, atZ t k z) syntaxCover fun t =>
    Probe.someOf (p := fun k => ∃ z, atZ t k z) Covered.naturals fun k =>
      Probe.someOf (p := atZ t k) syntaxCover (proofAt p u t k)

def shareTest (p : Table Tm) (u v : Tm) : Probe (Share (Fixed p) u v) :=
  Probe.someOf (p := fun z => Path (Fixed p) u z ∧ Path (Fixed p) v z) syntaxCover fun z =>
    (paths syntaxCover (Fixed p) u z).both (paths syntaxCover (Fixed p) v z)

def compareTest (p : Table Tm) (u v : Tm) : Probe (Compatible b p u v) :=
  either (strongTest p u) (either (strongTest p v) (either (flagTest d u v) (shareTest p u v)))

def keyTest (p : Table Tm) (u : Tm) :=
  (either (strongTest p u) (either (flagTest d u u) (campTest p u))).both
    (Probe.every (p := fun v : Tm × Tm => Compatible b p u v.1) p fun v =>
      compareTest d p u v.1)

def test (p : Table Tm) : Probe (Sound b p) :=
  Probe.every (p := fun u : Tm × Tm =>
    ReadyAt b p u.1 ∧ ∀ v ∈ p, Compatible b p u.1 v.1) p fun u => keyTest d p u.1

def rule (c : Covers b) : StrictSchedule.Rule G where
  good := Sound b
  skip x := Flag b x x
  check := test d
  except x := flagTest d x x
  start := by simp [Sound]
  extend := extend c

end FrontierResearch.Block
