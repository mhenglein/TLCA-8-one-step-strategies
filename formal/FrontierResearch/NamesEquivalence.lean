import FrontierResearch.NamesFirst

/-! Both directions are uniform transformations of positive tests. -/
namespace FrontierResearch.Names
open Beta Tm Strategy Cofinal Protect Block Eff Anchors
open Tail (G dev)
open Ray (stage targets develops)
open Ends (Infinite EscapeAt)
open Ends.Root (Member Stable)

variable {x y z u v t g f b : Tm} {A : Tm → Prop} {l m : List Tm} {i j : Nat}

def firstCheck (t : Tm) (i : Nat) : Probe (First t i) :=
  (Probe.check (root (stage t i) = true)).both
    (Probe.every (p := fun j => root (stage t j) = false) (List.range i) fun j =>
      Probe.check (root (stage t j) = false))

variable {δ : Type} {a n k : δ → Nat} {w : δ → Tm}

theorem firstCode (hw : C a w) (hk : C a k) :
    C a (fun i => (firstCheck (w i) (k i)).test (n i)) := by
  apply ((rootCode (C.orbit syntaxOps.star hw hk)).eq (C.const _ true)).and
  apply hk.range.all (g := fun i j => decide (root (stage (w i) j) = false))
  exact (rootCode (C.orbit syntaxOps.star (hw.carry _) (C.arg _ Nat))).eq (C.const _ false)

def extracted (d : Recognizer A) : Recognizer (Extract A) where
  check x := Probe.someOf (p := fun t => Periodic t ∧ A t ∧
    ∃ i, First t i ∧ stage t i = x) syntaxCover fun t =>
      (periodTest t).both ((d.check t).both (Probe.someOf
        (p := fun i => First t i ∧ stage t i = x) Covered.naturals fun i =>
          (firstCheck t i).both (Probe.check (stage t i = x))))
  code := by
    intro δ a n w hw hn
    have t := C.arg a Tm
    have k := hn.carry Tm
    have j := C.arg (extra a Tm) Nat
    have y := t.carry Nat
    have v := (Covered.nums k).any (g := fun i j =>
      (firstCheck i.2 j).test (n i.1) && decide (stage i.2 j = w i.1))
      ((firstCode (n := fun i => n i.1.1) y j).and
        ((C.orbit syntaxOps.star y j).eq ((hw.carry Tm).carry _)))
    apply (Covered.termsCover hn).any (g := fun i t => (periodTest t).test (n i) &&
      ((d.check t).test (n i) && (Covered.naturals.atDepth (n i)).any fun j =>
        (firstCheck t j).test (n i) && decide (stage t j = w i)))
    exact (periodCode t k).and ((d.code t k).and v)

def General := ∃ A, Enumerable A ∧ Unique A ∧ CoversFailures A

def AtRoots := ∃ A, Enumerable A ∧ Roots A ∧ Unique A ∧ Initial A

theorem equivalence : General ↔ AtRoots := by
  constructor
  · rintro ⟨A,e,c,h⟩
    obtain ⟨d⟩ := enumerable.mp e
    exact ⟨Extract A,enumerable.mpr ⟨extracted d⟩,extractRoots,extractUnique c,extractHits h⟩
  rintro ⟨A,e,a,c,h⟩
  obtain ⟨d⟩ := enumerable.mp e
  obtain ⟨m⟩ := enumerable.mp (recognized d)
  exact ⟨Named (Merge d),enumerable.mpr ⟨lifted m (mergedRoots a d)⟩,
    unique (mergedRoots a d) (mergedUnique c d),covers (mergedComplete a d h)⟩

theorem strategy (h : AtRoots) : ProtectBeta.Goal := by
  obtain ⟨_,e,a,c,g⟩ := h
  obtain ⟨d⟩ := enumerable.mp e
  exact sufficient d a c g

end FrontierResearch.Names
