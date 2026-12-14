import FrontierResearch.SeparatorStep

/-! Two uses of finite avoidance. Its global form implies the local
test. Independently, in a caught class with a closed member almost
all periodic terms have infinitely many returns above any fixed size. -/
namespace FrontierResearch.Separator
open Beta Tm Cofinal Strategy Protect Block Ends
open Tail (G)
open Diagonal (size Closed)
open Sources (Many)
open Count (Caught)
open Ends.Root (Member)
open Context (High)
variable {x y z u v a b s t : Tm} {n : Nat} {d : List (Tm × Tm)}
open Context (terms bounded)
open Sources (Pred)

def small (n : Nat) := (terms 0 n).filter (fun t => decide (size t ≤ n))

theorem low (i : u ∈ small n) : size u ≤ n :=
  of_decide_eq_true (List.mem_filter.mp i).2

theorem short (c : Closed u) (j : size u ≤ n) : u ∈ small n :=
  List.mem_filter.mpr ⟨bounded c j,decide_eq_true j⟩

theorem above (c : Closed u) (r : Avoid (small n) u v) : High (n+1) u v := by
  induction r with
  | nil => exact .nil _
  | cons e _ ih =>
    exact .cons ⟨e.1,Nat.lt_of_not_ge fun i => e.2 (short c i)⟩
      (ih (Seal.within c (.one e.1)))

theorem Large.many (p : Large n s) : Many (Pred (small n) s) := by
  intro l
  obtain ⟨u,h,a,_,r⟩ := p.2.2.2 (small n ++ l)
  have q := fun e => h (List.mem_append.mpr e)
  refine ⟨u,fun j => q (.inr j),a,fun j => q (.inl j),?_,?_⟩
  · exact fun j => Nat.not_le_of_gt p.2.2.1 (low j)
  · exact r.avoid (fun _ m => Nat.lt_succ_of_le (low m))

theorem required (e : EscapeCondition) : Test := by
  intro n d a b s t c j _ p q r f _ l
  have k := (c _ j).2.2.1
  have h := down G ((red r).trans (.cons (Ray.edge k) (red f)))
  obtain ⟨u,i,g,h'⟩ := Sources.many e (small n) s t h p.many q.many l
  have a' := Seal.within p.1 (reaches G g.1.recurs (sym G g.same))
  exact ⟨u,i,g.1,strictPath c (above a' g.2.2.2),strictPath c (above a' h'.2.2.2)⟩

theorem typical (c : Closed x) (h : Caught x) (n) : Most x (Large n) := by
  obtain ⟨_,l,r⟩ := Origins.activeCover h (small n)
  refine ⟨l,fun t i e p => ?_⟩
  obtain ⟨z,_,a,b⟩ := r _ i e p
  have k := Seal.within c (reaches G p.recurs e)
  refine ⟨k,p,Nat.lt_of_not_ge (fun j => b.2.1 (short k j)),fun m => ?_⟩
  obtain ⟨u,g,j,f⟩ := a m
  have k' := Seal.within c (reaches G g.2.recurs g.1)
  exact ⟨u,j,g.2,above k (b.toOrigin.trans f.toTarget),
    above k' (f.toOrigin.trans b.toTarget)⟩

end FrontierResearch.Separator
