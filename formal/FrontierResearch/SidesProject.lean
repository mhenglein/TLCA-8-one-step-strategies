import FrontierResearch.OriginsPair
import FrontierResearch.SyncRange

/-! Project component comparisons to a common number of developments.
The outer application is left in place, even at a root redex. -/
namespace FrontierResearch.Sides
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open Ray (stage develops targets)
open Ends.Root (Member left right Box)
open Context (Span ClearCycle spread)
open Origins (Active Round)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v w a b t f g r s : Tm} {n m i j : Nat} {l : List Tm}

theorem catchUp (e : Same G u f) :
    ∃ k, ∀ n ≥ k, ∀ y, G.Red f y → G.Red u (stage y n) := by
  obtain ⟨c,p,q⟩ := e
  obtain ⟨k,h⟩ := Ends.Seal.eventually q
  refine ⟨k,fun n b y r => ?_⟩
  obtain ⟨m,w⟩ := Context.span r
  have a := (Sync.shift w n).red
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le b
  apply Path.trans _ a
  rw [Ray.add]
  exact (p.trans h).trans (develops _ _)

theorem together (f a : Tm) (n : Nat) :
    Span n (f ⬝ a) (stage f n ⬝ stage a n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have e : Par (stage f n ⬝ stage a n) (stage f (n+1) ⬝ stage a (n+1)) :=
      .app (par_star (par_refl _)) (par_star (par_refl _))
    have h := ih.trans (.cons e (.nil _))
    rw [Nat.add_comm 1 n] at h
    exact h

def excluded (l : List Tm) (n : Nat) :=
  l.flatMap targets ++ spread (l ++ (spread l n ++ Box (l.map left) (l.map right))) n

theorem finish (p : Periodic t) (c : ClearCycle (excluded l n) t) (q : Span n t (f ⬝ a)) :
    Avoid l t (f ⬝ a) ∧ Avoid l (f ⬝ a) t ∧ (f ∉ l.map left ∨ a ∉ l.map right) := by
  have rev := Sync.turn q
  have h : stage t n ∉ spread (l ++ (spread l n ++ Box (l.map left) (l.map right))) n :=
    fun i => c n (List.mem_append.mpr (.inr i))
  have out := rev.outside (Nat.le_refl n) h
  have front : Avoid l t (f ⬝ a) := q.safe (Nat.le_refl n)
    (fun bad => out (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl bad)))))
  have r := rev.safe (Nat.le_refl n) h
  have w : Avoid l (f ⬝ a) (stage t n) := r.map fun _ _ e =>
    ⟨e.1,fun i => e.2 (List.mem_append.mpr (.inl i))⟩
  refine ⟨front,w.trans (Context.cycleBack p (fun j i => c j (List.mem_append.mpr (.inl i))) n),?_⟩
  by_cases i : f ∈ l.map left
  · exact .inr fun j => out (List.mem_append.mpr (.inr
    (List.mem_append.mpr (.inr (Root.box i j)))))
  exact .inl i

end FrontierResearch.Sides
