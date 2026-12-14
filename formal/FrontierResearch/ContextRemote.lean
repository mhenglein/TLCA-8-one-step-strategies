import FrontierResearch.ContextReturn

/-! A fixed depth suffices uniformly. Any missed periodic target outside the exceptional cycles would have every phase clear, which gives access by the earlier return lemma. -/
namespace FrontierResearch.Context
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open LiftHead (Walk)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j o : Nat} {l : List Tm}

open Ray (stage develops targets)
open Phase (wave)

/-- Only finitely many target cycles can meet this list. -/
def exceptions (l : List Tm) (o n : Nat) :=
  l.flatMap targets ++ spread (terms o n ++ spread l n) n

theorem keep (a : ClearCycle (exceptions l o n) t) :
    ClearCycle (l.flatMap targets) t :=
  fun i b => a i (List.mem_append.mpr (.inl b))

theorem remotePhase {s} (p : Periodic t) (c : ClosedAt o t) (a : ClearCycle (exceptions l o n) t)
    (b : ¬ Avoid l s t) (k : Nat) : Remote l s (stage t k) n := by
  intro i z e w
  have r := reverseWalk w
  have h : stage (stage t k) i ∉ spread (terms o n ++ spread l n) n := by
    rw [← Ray.add]
    exact fun j => a (k+i) (List.mem_append.mpr (.inr j))
  have d := r.outside e h
  have o : z ∉ spread l n := fun j => d (List.mem_append.mpr (.inr j))
  constructor
  · have q := Seal.within c ((develops t k).trans (headRed w.path))
    apply Nat.le_of_not_gt
    exact fun j => d (List.mem_append.mpr (.inl (bounded q (Nat.le_of_lt j))))
  intro j u g y q
  have m : Avoid l z (stage t (k+i)) := by
    rw [Ray.add]
    exact r.safe e (fun w => h (List.mem_flatMap.mpr (by
      obtain ⟨v,r,t⟩ := List.mem_flatMap.mp w
      exact ⟨v,List.mem_append.mpr (.inr
        (List.mem_flatMap.mpr ⟨v,r,Phase.center _ _⟩)),t⟩)))
  exact b (((q.trans (y.safe g o)).trans m).trans (cycleBack p (keep a) _))

theorem threshold (l : List Tm) (o : Nat) :
    ∃ n, ∀ s t, ClosedAt o s → G.Red s t → Tall n s → Remote l s t n →
      Miss (l.flatMap targets) t := by
  obtain ⟨d,a⟩ := limit (l.flatMap targets)
  obtain ⟨n,b⟩ := free (good l d o o id id 0 Frame.start Frame.start fun x => Span.nil x)
  refine ⟨n,fun s t c r g w y i p => ?_⟩
  exact b s s t ⟨c,g.self,w.size,r,.nil _,g,w,fun _ _ => ⟨y,p,Nat.le_of_lt (a _ i)⟩⟩

theorem late {s : Tm} (p : Periodic t) (w : Drifts t)
    (c : ClosedAt o s) (r : G.Red s t) (a : ClearCycle (exceptions l o n) t)
    (b : ∀ s t, ClosedAt o s → G.Red s t → Tall n s → Remote l s t n →
      Miss (l.flatMap targets) t)
    (q : Tall n s) (d : Miss l s) : Avoid l s t := by
  apply Classical.byContradiction
  intro y
  apply y
  refine ReturnHead.access d r w p ?_
  intro i
  exact b s _ c (r.trans (develops t i)) q (remotePhase p (Seal.within c r) a y i)

end FrontierResearch.Context
