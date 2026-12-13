import FrontierResearch.SyncVariable

/-! Only finitely many periodic terms are within any fixed parallel distance of a finite set, even allowing arbitrary simultaneous development coincidences. -/
namespace FrontierResearch.Sync
open Beta Tm Strategy Cofinal Protect Block Ends
open Tail (G)
open Ray (stage)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j : Nat} {l : List Tm}

open Ray (develops Repeats)
open Context (Span)
open Count DirectedReturn

theorem shift (p : Span n x y) (k) : Span n (stage x k) (stage y k) := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (Ray.tracks e k) ih

theorem turn (p : Span n x y) : Span n y (stage x n) := by
  induction p with
  | nil => exact .nil _
  | @cons x y z m e _ ih =>
    have a := ih.trans (.cons (Ray.tracks (par_star e) m) (.nil _))
    rw [Nat.add_comm,Ray.add]
    exact a

theorem Near.edge (p : Par x y) : Near 1 x y := ⟨0,0,.cons p (.nil _)⟩

theorem Near.reverse (e : Near n x y) : Near n y x := by
  obtain ⟨i,j,p⟩ := e
  exact ⟨j,i+n,by rw [Ray.add]; exact turn p⟩

theorem Near.trans (e : Near n x y) (h : Near m y z) : Near (n+m) x z := by
  obtain ⟨i,j,p⟩ := e
  obtain ⟨k,r,q⟩ := h
  refine ⟨i+k,r+j,?_⟩
  rw [Ray.add,Ray.add,Nat.add_comm n]
  apply (shift p k).trans
  rw [← Ray.add,Nat.add_comm,Ray.add]
  exact shift q j

theorem Near.same (e : Near n x y) : Same G x y := by
  obtain ⟨i,j,p⟩ := e
  exact tr G (down G ((develops _ i).trans p.red)) (sym G (down G (develops _ j)))

/-- A single recurrent value on the development orbit of the target
suffices. It can be chosen before looking at any candidate source. -/
theorem few (y : Tm) (n : Nat) :
    Almost (fun t => Periodic t → ¬ Near n t y) := by
  by_cases r : Repeats y
  · obtain ⟨z,h⟩ := Ray.often r
    refine (Context.clearMost (Phase.wave z n)).imp ?_
    intro t c p e
    obtain ⟨i,j,q⟩ := e.reverse
    obtain ⟨u,b,f⟩ := h i
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le b
    rw [Ray.add] at f
    have a := shift q k
    rw [f,← Ray.add] at a
    exact c p (j+k) a.mem
  exact ⟨[],fun _ _ p e => r (transfer e.same p.repeats)⟩

theorem far (l : List Tm) (n : Nat) :
    Almost (fun t => Periodic t → ∀ y ∈ l, ¬ Near n t y) := by
  have q := Almost.all (l := l) (P := fun y t => Periodic t → ¬ Near n t y)
    (fun y _ => few y n)
  exact q.imp fun _ b p y a => b _ a p

theorem deep (r : Infinite x) (l : List Tm) (n : Nat) :
    ∃ t, Root.Member x t ∧ ∀ y ∈ l, ¬ Near n t y := by
  obtain ⟨m,f⟩ := far l n
  obtain ⟨t,e,p,k⟩ := r m
  exact ⟨t,⟨e,p⟩,f t k p⟩

end FrontierResearch.Sync
