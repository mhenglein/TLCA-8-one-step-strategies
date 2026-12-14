import FrontierResearch.SeparatorRemove

/-! When every exit from size n to a greater size is forbidden, any
surviving path ending above n must have stayed above n throughout. -/
namespace FrontierResearch.Separator
open Beta Tm Cofinal Strategy Protect Block Ends
open Tail (G)
open Diagonal (size Closed)
open Sources (Many)
open Count (Caught)
open Ends.Root (Member)
open Context (High)
variable {x y z u v a b s t : Tm} {n : Nat} {d : List (Tm × Tm)}

theorem boundary (n : Nat) : ∃ d, Cut n d ∧ ∀ a b, Rise n a b → (a,b) ∈ d := by
  classical
  let edges := (small n).flatMap (fun a => (steps a).map (Prod.mk a))
  refine ⟨edges.filter (fun e => decide (Rise n e.1 e.2)),fun _ i =>
    of_decide_eq_true (List.mem_filter.mp i).2,fun a b h => ?_⟩
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a,short h.1 (Nat.le_of_eq h.2.1),
    List.mem_map.mpr ⟨b,(mem_steps_iff_step a b).mpr h.2.2.1,rfl⟩⟩,decide_eq_true h⟩

theorem stay (full : ∀ a b, Rise n a b → (a,b) ∈ d) (p : Closed u)
    (q : n < size v) (r : Way n d u v) :
    n < size u ∧ Way (n+1) [] u v := by
  induction r with
  | nil => exact ⟨q,.nil _⟩
  | @cons i j _ e _ ih =>
    obtain ⟨f,g⟩ := ih (Seal.within p (.one e.1)) q
    have t := Nat.lt_of_le_of_ne e.2.1 (fun h =>
      e.2.2 (full i j ⟨p,h.symm,Ray.single e.1,f⟩))
    exact ⟨t,.cons ⟨e.1,t,by simp⟩ g⟩

theorem Large.lower (h : Large (n+1) s) : Large n s := by
  refine ⟨h.1,h.2.1,Nat.lt_of_succ_lt h.2.2.1,fun l => ?_⟩
  obtain ⟨u,i,p,r,f⟩ := h.2.2.2 l
  exact ⟨u,i,p,r.map fun _ _ j => ⟨j.1,Nat.le_of_succ_le j.2⟩,
    f.map fun _ _ j => ⟨j.1,Nat.le_of_succ_le j.2⟩⟩

theorem levels (h : Test) (c : Closed x) (a : Caught x) (n) : Pairs x n [] := by
  induction n with
  | zero => exact initial x
  | succ n ih =>
    obtain ⟨d,k,j⟩ := boundary n
    have old := removeList h (typical c a n) k ih
    intro s t e f p q l
    obtain ⟨u,i,b,r,w⟩ := old s t e f p.lower q.lower l
    have g := Seal.within p.1 (reaches G b.recurs (sym G (down G (red r))))
    exact ⟨u,i,b,(stay j g p.lower.2.2.1 r).2,(stay j g q.lower.2.2.1 w).2⟩

end FrontierResearch.Separator
