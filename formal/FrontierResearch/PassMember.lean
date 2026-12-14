import FrontierResearch.PassPath

/-! A periodic filling has periodic representatives in both coordinates. We do not assume the filling map injective. -/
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

theorem again (h : Periodic t) (n) : ∃ i, n ≤ i ∧ stage t i = t := by
  obtain ⟨k,e⟩ := h
  exact ⟨n*(k+1),by rw [Nat.mul_succ]; omega,Phase.back e n⟩

theorem repeatsOfSmall (h : ∀ n, ∃ i, n ≤ i ∧ size (stage x i) ≤ m) : Ray.Repeats x := by
  apply Classical.byContradiction
  intro f
  obtain ⟨L,d⟩ := smallSet x m
  obtain ⟨n,e⟩ := Ray.leaves f L
  obtain ⟨i,k,q⟩ := h n
  exact e i k (d _ (develops x i) q)

theorem repeatBoth (p : Linear k x) (c : Often k x) (d : Periodic (fill k a x)) :
    Ray.Repeats x ∧ Ray.Repeats a := by
  have h (n) : ∃ i, n ≤ i ∧ size (stage x i) ≤ size (fill k a x) ∧
      size (stage a i) ≤ size (fill k a x) := by
    obtain ⟨i,e,r⟩ := again d n
    rw [rounds p c] at r
    have m := (independent p c (develops x i)).weight (stage a i)
    rw [r] at m
    have := positive (stage x i)
    have := positive (stage a i)
    exact ⟨i,e,by omega,by omega⟩
  constructor
  · apply repeatsOfSmall (m := size (fill k a x))
    intro n
    obtain ⟨i,u,v,_⟩ := h n
    exact ⟨i,u,v⟩
  apply repeatsOfSmall (m := size (fill k a x))
  intro n
  obtain ⟨i,u,_,v⟩ := h n
  exact ⟨i,u,v⟩

theorem splitMember (p : Linear k x) (c : Often k x) (d : Member (fill k a x) t) :
    ∃ u b, t = fill k b u ∧ Member x u ∧ Member a b := by
  obtain ⟨u,b,rfl,h,j⟩ := splitPath p c (reaches G d.2.recurs d.1)
  have q := p.tail h
  have z := persist p c h
  obtain ⟨f,g⟩ := repeatBoth q z d.2
  obtain ⟨m,v⟩ := Phase.eventual f
  obtain ⟨n,w⟩ := Phase.eventual g
  obtain ⟨i,e,r⟩ := again d.2 (m+n)
  rw [rounds q z] at r
  exact ⟨_,_,r.symm,⟨down G (h.trans (develops u i)),v i (by omega)⟩,
    down G (j.trans (develops b i)),w i (by omega)⟩

end FrontierResearch.Passage
