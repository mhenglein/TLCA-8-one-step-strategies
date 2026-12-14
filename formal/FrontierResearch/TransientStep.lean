import FrontierResearch.TransientSelect
import FrontierResearch.NamesEquivalence

/-! Selection is uniform on each periodic class, including the choice of period. -/
namespace FrontierResearch.Transient
open Beta Tm Strategy Cofinal Protect Block Eff Ends Ends.Seal
open Diagonal (ClosedAt Closed size)
open Ends.Root (Member)
open Tail (G)
open Ray (stage develops)
open Proper (need least)

variable {x y z u v t w m : Tm} {k n i j r : Nat}

open Names (root)

theorem pickEq {s : Nat} (p : Period x r) (q : Period y s)
    (e : Same G x y) (c : ClosedAt k x) : pick x k r = pick y k s := by
  have a : Member x y := ⟨e,s,q⟩
  have b := within c (reaches G a.2.recurs e)
  have transfer (i) := invariant (inert i).1 (show Periodic x from ⟨r,p⟩) a (k := k)
  apply Nat.le_antisymm
  · exact Nat.le_of_not_lt fun h => (prior p k (size x)).2 _ h
      ((transfer _).mpr (chosen q b))
  exact Nat.le_of_not_lt fun h => (prior q k (size y)).2 _ h
    ((transfer _).mp (chosen p c))

theorem equalNeed (p : Periodic x) (a : Member x y) : need x = need y := by
  exact Nat.le_antisymm (Proper.cheaper (ofPath (reaches G p.recurs (sym G a.1))))
    (Proper.cheaper (ofPath (reaches G a.2.recurs a.1)))

theorem rootFill (k i x) : root (fill k (tag i) x) = root x := by
  cases x with
  | var j =>
    rw [fill,subst,put]
    split <;> rfl
  | lam => rfl
  | app f a =>
    cases f with
    | lam | app => rfl
    | var j =>
      rw [fill,subst,subst,put]
      split <;> rfl

def step (k r : Nat) (x : Tm) := fill k (tag (pick x (k+1) r)) x

theorem stepTest (p : Period x r) (c : ClosedAt (k+1) x) :
    Test x k (tag (pick x (k+1) r)) :=
  ⟨⟨r,p⟩,c,(inert _).1,chosen p c⟩

theorem periodStep (p : Period x r) (k) : Period (step k r x) r := by
  unfold step Period
  rw [iter (.inl (inert _).1),p]

theorem commonStep {s : Nat} (p : Period x r) (c : ClosedAt (k+1) x)
    (q : Period y s) (e : Same G x y) : Same G (step k r x) (step k s y) := by
  unfold step
  rw [← pickEq p q e c]
  exact (sendMember (inert _).1 k (show Member x y from ⟨e,s,q⟩)).1

theorem equalStep {s : Nat} (p : Period x r) (c : ClosedAt (k+1) x)
    (q : Period y s) (e : Same G x y) (h : step k r x = step k s y) : x = y := by
  unfold step at h
  rw [← pickEq p q e c] at h
  exact inject (stepTest p c) ⟨refl G _,r,p⟩ ⟨e,s,q⟩ h

end FrontierResearch.Transient
