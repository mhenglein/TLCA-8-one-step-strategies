import FrontierResearch.PassDescent

/-! Count binders and right turns on the path to the unique free marker. Application on the left spine costs nothing. -/
namespace FrontierResearch.Marker
open Beta Tm Cofinal Strategy Protect Block Ends Count Context Passage Diagonal
open Tail (G)
open Seal (fill put binder unchanged)
open Root (Member)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b f g t : Tm} {k i j n m o : Nat}

inductive Depth : Nat → Tm → Nat → Prop where
  | mark (k : Nat) : Depth k (var k) 0
  | lam {k n : Nat} {x : Tm} : Depth (k+1) x n → Depth k (lam x) (n+1)
  | left {k n : Nat} {x y : Tm} : Depth k x n → ClosedAt k y → Depth k (x ⬝ y) n
  | right {k n : Nat} {x y : Tm} : ClosedAt k x → Depth k y n → Depth k (x ⬝ y) (n+1)

theorem measured (p : Once k x) : ∃ n, Depth k x n := by
  obtain ⟨_,g⟩ := p
  induction g with
  | slot => exact ⟨_,.mark _⟩
  | lam _ ih => obtain ⟨_,a⟩ := ih; exact ⟨_,.lam a⟩
  | left _ c ih => obtain ⟨_,a⟩ := ih; exact ⟨_,.left a c⟩
  | right c _ ih => obtain ⟨_,a⟩ := ih; exact ⟨_,.right c a⟩

theorem Depth.once (p : Depth k x n) : Once k x := by
  induction p with
  | mark => exact ⟨_,One.start _⟩
  | lam _ ih => obtain ⟨_,a⟩ := ih; exact ⟨_,.lam a⟩
  | left _ c ih => obtain ⟨_,a⟩ := ih; exact ⟨_,.left a c⟩
  | right c _ ih => obtain ⟨_,a⟩ := ih; exact ⟨_,.right c a⟩

theorem Depth.fresh (h : Depth k x n) : ¬ ClosedAt k x := by
  induction h with
  | mark => exact Nat.lt_irrefl _
  | lam _ ih => exact ih
  | left _ _ ih => exact fun c => ih c.1
  | right _ _ ih => exact fun c => ih c.2

theorem Depth.sub (h : Depth k x n) {σ : Nat → Tm}
    (p : ∀ i, i < k → ClosedAt m (σ i)) (w : σ k = var m) :
    Depth m (subst σ x) n := by
  induction h generalizing σ m with
  | mark => rw [subst,w]; exact .mark _
  | left _ c ih => exact .left (ih p w) (scopeSub c p)
  | right c _ ih => exact .right (scopeSub c p) (ih p w)
  | lam _ ih => exact .lam (ih (scopedUp p) (by rw [up,w,shift_eq]; rfl))

theorem Depth.shift (h : Depth k x n) : Depth (k+1) (Tm.shift 1 x) n := by
  rw [shift_eq,← sid x,rs]
  exact h.sub (fun _ e => Nat.succ_lt_succ e) rfl

theorem Depth.beta (h : Depth (k+1) b n) (c : ClosedAt k a) :
    Depth k (Tm.beta b a) n := by
  refine h.sub (σ := betaSub a) ?_ rfl
  intro i e
  cases i with
  | zero => exact c
  | succ => exact Nat.lt_of_succ_lt_succ e

end FrontierResearch.Marker
