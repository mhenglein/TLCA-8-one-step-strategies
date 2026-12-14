import FrontierResearch.PassSlot

/-! Filling an isolated variable changes neither the position of surrounding redexes nor the schedule of complete development. The payload may have free variables. -/
namespace FrontierResearch.Passage
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b c f g t : Tm} {n m k i j : Nat}
open Diagonal (size ClosedAt Closed)
open Seal (put fill binder unchanged)
open Ray (stage develops)
open Root (Member)
variable {l : List Tm}

theorem Slot.notSmall (p : Slot k x) : ¬ ClosedAt k x := by
  induction p with
  | unit => exact Nat.lt_irrefl _
  | lam _ ih => exact ih
  | left _ _ _ ih => exact fun h => ih h.1
  | right _ _ ih => exact fun h => ih h.2

theorem Slot.weight (p : Slot k x) (a) : size (fill k a x) + 1 = size a + size x := by
  induction p generalizing a with
  | unit => simp [fill,subst,put,size]
  | @lam k x _ ih =>
    rw [fill,subst,binder,size,size]
    have v := ih (shift 1 a)
    rw [shift_eq,sizeRen] at v
    rw [shift_eq]
    unfold fill at v
    omega
  | @left k f u _ _ c ih =>
    change size (fill k a f ⬝ fill k a u) + 1 = _
    rw [unchanged c,size,size]
    specialize ih a
    omega
  | @right k f u c _ ih =>
    change size (fill k a f ⬝ fill k a u) + 1 = _
    rw [unchanged c,size,size]
    specialize ih a
    omega

theorem Slot.less (p : Slot k x) (s : Often k x) (a) : size a < size (fill k a x) := by
  have h := p.weight a
  have e : 1 < size x := by
    cases p with
    | unit =>
      obtain ⟨_,r,i⟩ := s _ (.nil _)
      cases r with
      | nil => cases i
      | cons e _ => cases e
    | lam => exact Nat.succ_lt_succ (positive _)
    | left | right => exact Nat.succ_lt_succ (Nat.add_pos_left (positive _) _)
  omega

theorem Slot.inner (p : Slot k x) (e : Step a b) : Step (fill k a x) (fill k b x) := by
  induction p generalizing a b with
  | unit => simpa [fill,subst,put] using e
  | lam _ ih =>
    simp only [fill,subst,binder,shift_eq]
    exact .lam (ih (Enumeration.renamed e _))
  | @left k f u _ _ c ih =>
    change Step (fill k a f ⬝ fill k a u) (fill k b f ⬝ fill k b u)
    rw [unchanged c,unchanged c]
    exact .appLeft (ih e)
  | @right k f u c _ ih =>
    change Step (fill k a f ⬝ fill k a u) (fill k b f ⬝ fill k b u)
    rw [unchanged c,unchanged c]
    exact .appRight (ih e)

theorem fillLam (h : f ≠ var k) (e : fill k a f = lam b) :
    ∃ u, f = lam u ∧ b = subst (up (put k a)) u := by
  cases f with
  | var i =>
    have g : i ≠ k := fun r => h (congrArg var r)
    simp [fill,subst,put,g] at e
  | app => cases e
  | lam => exact ⟨_,rfl,(Tm.lam.inj e).symm⟩

end FrontierResearch.Passage
