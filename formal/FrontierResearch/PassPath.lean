import FrontierResearch.PassSeparate

/-! Separate the coordinates throughout any finite reduction, including a path to a periodic point. -/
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

theorem splitPath (p : Linear k x) (c : Often k x) (r : G.Red (fill k a x) t) :
    ∃ u b, t = fill k b u ∧ G.Red x u ∧ G.Red a b := by
  apply r.snocInd (motive := fun y => ∃ u b, y = fill k b u ∧ G.Red x u ∧ G.Red a b)
    ⟨x,a,rfl,.nil _,.nil _⟩
  rintro _ _ _ ⟨u,b,rfl,h,j⟩ e
  rcases separate (.inl (independent p c h)) (Ray.single e) with ⟨_,d,rfl⟩|⟨_,d,rfl⟩
  · exact ⟨_,_,rfl,h.trans (.one (Ray.edge d)),j⟩
  exact ⟨_,_,rfl,h,j.trans (.one (Ray.edge d))⟩

theorem both (p : Linear k x) (c : Often k x) (h : G.Red x u) (j : G.Red a b) :
    G.Red (fill k a x) (fill k b u) := by
  have move := independent p c h
  have outer : G.Red (fill k a x) (fill k a u) := by
    induction h with
    | nil => exact .nil _
    | cons e _ ih =>
      exact .cons (Ray.edge (Seal.send (put k a) (Ray.single e)))
        (ih (p.tail (.one e)) (persist p c (.one e)) move)
  apply outer.trans
  clear outer
  induction j with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (Ray.edge (move.inner (Ray.single e))) ih

theorem combine (p : Linear k x) (c : Often k x) (h : Member x u) (j : Member a b) :
    Member (fill k a x) (fill k b u) := by
  have r := reaches G h.2.recurs h.1
  refine ⟨down G (both p c r (reaches G j.2.recurs j.1)),?_⟩
  obtain ⟨i,s⟩ := h.2
  obtain ⟨j,t⟩ := j.2
  refine ⟨(i+1)*(j+1)-1,?_⟩
  have pos : 0 < (i+1)*(j+1) := Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
  unfold Period
  rw [Nat.sub_add_cancel (by omega),rounds (p.tail r) (persist p c r),Phase.back t,
      Nat.mul_comm,Phase.back s]

theorem smallSet (x : Tm) (n) :
    ∃ L : List Tm, ∀ y, G.Red x y → size y ≤ n → y ∈ L :=
  ⟨terms (Proper.need x) n,fun _ h =>
    bounded (Seal.within ((Proper.least x _).mpr (Nat.le_refl _)) h)⟩

end FrontierResearch.Passage
