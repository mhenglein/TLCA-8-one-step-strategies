import FrontierResearch.DelayShape

/-! Classify the components of a fixed point by the equation d²u = E(u). -/
namespace FrontierResearch.Delay
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b c f g t : Tm} {n m k i j : Nat}
open Clock (I)
open Diagonal (Closed ClosedAt size substClosed)
open Ray (stage chain shrink count)
open Root (Member)
open DirectedReturn
variable {l : List Tm}

def Shape (t : Tm) := ∃ x y, t = x ⬝ y ∧ Part x ∧ Part y

theorem shapeStep (h : Shape x) (e : Step x y) : Shape y := by
  obtain ⟨f,a,rfl,p,q⟩ := h
  cases e with
  | appLeft g => exact ⟨_,_,rfl,p.step g,q⟩
  | appRight g => exact ⟨_,_,rfl,p,q.step g⟩
  | root =>
    cases p with
    | more h =>
      change Shape (_ ⬝ subst (betaSub _) _)
      rw [constSub h.closed]
      exact ⟨_,_,rfl,q,h⟩

theorem shape (h : G.Red (point 0) t) : Shape t :=
  h.snocInd (motive := Shape) ⟨_,_,rfl,.more (.half 1),.more (.base 0)⟩
    (fun _ _ _ p e => shapeStep p (Ray.single e))

theorem starD (n) : star (D n) = E (B n.pred) := by
  cases n with
  | zero => rfl
  | succ i => exact starC i

theorem components (p : Part x) (h : star (x ⬝ y) = x ⬝ y) :
    ∃ u, Part u ∧ x = E u ∧ y = star u ∧ star (star u) = E u := by
  cases p with
  | base i =>
    change star (B i) ⬝ star y = _ at h
    rw [starAny] at h
    cases h
  | half i =>
    change star (D i) ⬝ star y = _ at h
    rw [starD] at h
    cases h
  | @more u p =>
    rw [develop (Seal.within p.closed (G.develops u))] at h
    obtain ⟨e,rfl⟩ := Tm.app.inj h
    exact ⟨_,p,rfl,rfl,e⟩

theorem readB (h : E (B i) = E (B j)) : i = j := by
  have r := congrArg size h
  simp only [E,B,size,count] at r
  omega

theorem readD (h : E (D i) = E (D j)) : i = j := by
  have r := congrArg size h
  simp only [E,D,size,count] at r
  omega

theorem normalShape (p : Part u) (h : star (star u) = E u) :
    ∃ n, u = layers n (B 0) ∨ u = layers n (C 0) := by
  induction p with
  | base i =>
    rw [starAny,starC] at h
    have e := readB h
    simp only [Nat.pred_eq_sub_one] at e
    obtain rfl : i = 0 := by omega
    exact ⟨0,.inl rfl⟩
  | half i =>
    rw [starD,starE,starAny] at h
    have e := readD (i := i.pred.pred+1) h
    simp only [Nat.pred_eq_sub_one] at e
    obtain rfl : i = 1 := by omega
    exact ⟨0,.inr rfl⟩
  | more p ih =>
    rw [starE,starE] at h
    obtain ⟨n,e⟩ := ih (Tm.app.inj (Tm.lam.inj h)).2
    exact ⟨n+1,e.imp (congrArg E) (congrArg E)⟩

end FrontierResearch.Delay
