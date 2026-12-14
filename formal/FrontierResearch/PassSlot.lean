import FrontierResearch.PassIsolate

/-! Identifying the one independent position in every reduct. -/
namespace FrontierResearch.Passage
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b c f g t : Tm} {n m k i j o : Nat}
open Diagonal
open Sync (Match Blocked)

/-- One free occurrence of index k, never the function of an application.
All the other leaves point to enclosing binders. -/
inductive Slot : Nat → Tm → Prop where
  | unit (k : Nat) : Slot k (.var k)
  | lam {k : Nat} {b : Tm} : Slot (k+1) b → Slot k (.lam b)
  | left {k : Nat} {f a : Tm} : Slot k f → f ≠ var k → ClosedAt k a → Slot k (f ⬝ a)
  | right {k : Nat} {f a : Tm} : ClosedAt k f → Slot k a → Slot k (f ⬝ a)

theorem uncovered (p : Once k x) (h : ¬ Mask k x) : Slot k x := by
  obtain ⟨_,g⟩ := p
  induction g with
  | slot => exact .unit _
  | lam _ ih =>
    apply Slot.lam
    apply ih
    rintro ⟨y,m,c⟩
    have s : up var = var := by funext i; cases i <;> rfl
    exact h ⟨_,.lam (by rw [s]; exact m),c⟩
  | left _ c ih =>
    refine .left (ih ?_) ?_ c
    · rintro ⟨y,m,h'⟩
      exact h ⟨_,.app m (matching _ _),h',c⟩
    · rintro rfl
      exact h (hidden _ (.first (Nat.le_refl _)))
  | right c _ ih =>
    refine .right c (ih ?_)
    rintro ⟨y,m,h'⟩
    exact h ⟨_,.app (matching _ _) m,c,h'⟩

theorem independent (p : Linear o x) (h : Often o x) (r : G.Red x y) : Slot o y :=
  uncovered (p _ r) (persist p h r).visible

end FrontierResearch.Passage
