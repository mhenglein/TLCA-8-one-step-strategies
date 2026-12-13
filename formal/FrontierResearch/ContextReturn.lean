import FrontierResearch.ContextDescent

/-! A short weak head prefix can be reversed to a development phase. Avoidance follows from avoiding a finite set of parallel targets. -/
namespace FrontierResearch.Context
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open LiftHead (Walk)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j : Nat} {l : List Tm}

open Ray (stage develops targets)
open Phase (wave)

def spread (l : List Tm) (n : Nat) := l.flatMap (fun x => wave x n)

theorem Span.mem (p : Span n x y) : y ∈ wave x n := by
  induction p with
  | nil => exact Phase.center _ _
  | cons e _ ih => exact Phase.before e ih

theorem Span.outside (p : Span i x y) (b : i ≤ n) (h : y ∉ spread l n) :
    x ∉ l := fun u => h (List.mem_flatMap.mpr ⟨x,u,Phase.grow b p.mem⟩)

theorem Span.safe (p : Span i x y) (b : i ≤ n) (h : y ∉ spread l n) :
    Avoid l x y := by
  induction p with
  | nil => exact .nil _
  | @cons x u y m e p ih =>
    have q : Avoid l x u := (Ray.serialize e).map fun _ _ a =>
      ⟨a.1,(Span.cons a.2 p).outside b h⟩
    exact q.trans (ih (by omega) h)

theorem reverseWalk (p : Walk n x z) : Span n z (stage x n) := by
  induction p with
  | nil => exact .nil _
  | @cons x y z m e _ ih =>
    have d : Par (stage y m) (stage x (m+1)) := by
      rw [Nat.add_comm, Ray.add]
      exact Ray.tracks (LiftHead.first e) m
    have a := ih.trans (.cons d (.nil _))
    rwa [Nat.add_comm 1] at a

def ClearCycle (l : List Tm) (t : Tm) := ∀ i, stage t i ∉ l

theorem clearMost (l : List Tm) : Almost (fun t => Periodic t → ClearCycle l t) := by
  have a := Almost.all (l := l) (P := fun u t => Periodic t → ¬ Phase.Around t u)
    fun u _ => avoidsPhase u
  exact a.imp fun _ q p j h => q _ h p ⟨j,rfl⟩

theorem cycleBack (p : Periodic t) (h : ClearCycle (l.flatMap targets) t) (i : Nat) :
    Avoid l (stage t i) t := by
  obtain ⟨k,d⟩ := p
  obtain ⟨j,b,e⟩ := hit d i
  rw [e]
  have a : ∀ u, j ≤ u → Avoid l (stage t j) (stage t u) := by
    intro u w
    induction w with
    | refl => exact .nil _
    | @step a _ ih => exact ih.trans (ReturnHead.safe (par_star (par_refl _)) (h (a+1)))
  have r := a (k+1) (Nat.le_of_lt (List.mem_range.mp b))
  rwa [show stage t (k+1) = t from d] at r

end FrontierResearch.Context
