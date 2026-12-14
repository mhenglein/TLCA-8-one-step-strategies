import FrontierResearch.LinearMark
import FrontierResearch.LinearRelevant

/-! A linear suffix of any requested length can force a forbidden edge even with infinite returns. -/
namespace FrontierResearch.Linear
open Beta Tm Cofinal Strategy Protect Block Ends
open Diagonal (size Closed ClosedAt)
open Context (High)
open Forced (Normal Sole E K layers)
open Delay (anyScope constSub)
open Separator (Way Large Common)
local infixl:70 " ⬝ " => Tm.app
variable {x y z a b : Tm} {r i k : Nat}

open Separator (uses Erase Entry)

theorem relevantA (r) : Relevant (A r) := by
  have t : Relevant (F (var 2)) := by
    simp [F,E,Forced.V,Forced.push,Relevant,uses]
  have h (i) : Relevant (nest (var 0) (F (var 2)) i) := by
    induction i with
    | zero => exact t
    | succ _ ih => exact ⟨trivial,ih⟩
  refine ⟨?_,h r⟩
  cases r with
  | zero => decide
  | succ i =>
    rw [nest,uses,show uses 0 (var 0) = 1 by rfl]
    omega

theorem relevant (r i) : Relevant (stack r i) := by
  have h : Relevant H := by simp [H,uses,Relevant]
  have q : Relevant (K 0) := by
    simp [K,Forced.binders,Forced.selector,uses,Relevant]
  have p (j) : Relevant (layers 0 j (base r)) := by
    induction j with
    | zero => exact ⟨⟨relevantA _,h⟩,relevantA _⟩
    | succ j ih =>
      refine ⟨?_,⟨trivial,trivial⟩,ih⟩
      change 0 < uses 0 (Forced.V 0 1 ⬝ layers 0 j (base r))
      rw [uses,show uses 0 (Forced.V 0 1) = 2 by rfl]
      omega
  exact ⟨p _,q⟩

theorem survives (p : Relevant x) (h : Tail.G.Red x y) : Relevant y := by
  induction h with
  | nil => exact p
  | cons e _ ih => exact ih (p.step (Ray.single e))

theorem entry (r) : Entry (floorSize r) (cut r) (stack r 1) (U r 0) (stack r 0) := by
  intro u p s
  have h : ¬ Erase u (U r 0) := (survives (relevant _ _) (Separator.red p)).noErase
  refine .inl ⟨?_,h⟩
  apply Nat.le_of_not_gt
  intro j
  exact h (Separator.steep s (by rw [sizeU]; omega))

/-- The marked step persists through r legal linear choices. At every
intervening term any other redex position gives the same next term. -/
theorem exampleFamily (r : Nat) (p : 2 ≤ r) :
    Separator.Cut (floorSize r) (cut r) ∧
    (U r 0,stack r 0) ∈ cut r ∧ Separator.Copies (U r 0) (stack r 0) ∧
    Large (floorSize r) (stack r 1) ∧ Large (floorSize r) (stack r 0) ∧
    stack r 1 ≠ stack r 0 ∧
    Way (floorSize r) (cut r) (stack r 1) (U r r) ∧
    Way (floorSize r) (cut r) (U r r) (U r 0) ∧
    Way (floorSize r) (cut r) (stack r 0) (stack r 0) ∧
    Entry (floorSize r) (cut r) (stack r 1) (U r 0) (stack r 0) ∧
    (∀ i, ¬ Way (floorSize r) (cut r) (U r i) (stack r 0)) ∧
    (∀ i, Residual.erase (marked r i) = U r i ∧
      marks (marked r i) = 1 ∧ validMarks (marked r i)) ∧
    (∀ i, Once (marked r (i+1)) (marked r i) ∧
      Residual.Contract (marked r (i+1)) (marked r i) ∧
      (∀ y, Step (U r (i+1)) y → y = U r i)) ∧
    Common (floorSize r) (cut r) (stack r 1) (stack r 0) := by
  have c := crossing r
  exact ⟨valid r,.head _,Separator.grows c.2.2.1 (c.2.1 ▸ c.2.2.2),
    live p 1,live p 0,by
      intro h
      have z := congrArg size h
      rw [sizeStack,sizeStack] at z
      omega,
    prefixPath p,route r r,.nil _,entry r,blocked r,
    fun i => ⟨clean _ _,single _ _⟩,
    fun i => ⟨transfer _ _,(transfer _ _).residual,fun _ e => forced _ _ e⟩,
    Separator.largePath (valid r) (live p 1) (Separator.strictPath (valid r) (back p 0))⟩

end FrontierResearch.Linear
