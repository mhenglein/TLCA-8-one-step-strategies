import FrontierResearch.OriginsPair

/-! The global avoidance question reduces to ordinary intersections.
Every endpoint, including that of a path of length zero, survives. -/
namespace FrontierResearch.Sources
open Beta Tm Cofinal Strategy Protect Block Ends
open Tail (G)
open Ray (stage targets)
open Ends.Root (Member)
open Origins (Active)
open Context (Span ClearCycle spread)
variable {x y z w t s : Tm} {n : Nat} {l d : List Tm}

/-- Periodic sources of safe paths to a target. Neither the target
nor the intermediate terms have to be periodic. -/
def Pred (l : List Tm) (z t : Tm) :=
  Periodic t ∧ t ∉ l ∧ z ∉ l ∧ Avoid l t z

def Many (A : Tm → Prop) := ∀ d : List Tm, ∃ t, t ∉ d ∧ A t

def Intersection :=
  ∀ (l : List Tm) (z w : Tm), Same G z w → Many (Pred l z) → Many (Pred l w) →
    ∃ s, Pred l z s ∧ Pred l w s

def InfiniteIntersection :=
  ∀ (l : List Tm) (z w : Tm), Same G z w → Many (Pred l z) → Many (Pred l w) →
    Many (fun s => Pred l z s ∧ Pred l w s)

theorem Pred.same (p : Pred l z t) : Same G t z :=
  down G (p.2.2.2.map fun _ _ e => e.1)

theorem active (h : Active x l z) : Same G x z ∧ Many (Pred l z) := by
  obtain ⟨t,m,_,r⟩ := h.from
  refine ⟨tr G m.1 (down G (r.map fun _ _ e => e.1)),fun d => ?_⟩
  obtain ⟨s,p,o,u⟩ := h d
  exact ⟨s,o,p.2,u.2.1,u.1,u.toOrigin⟩

theorem escape (b : Intersection) : EscapeCondition := by
  apply Origins.criterion.mpr
  intro _ _ _ _ _ _ l z w g h
  obtain ⟨e,p⟩ := active g
  obtain ⟨f,q⟩ := active h
  obtain ⟨s,a,c⟩ := b l z w (tr G (sym G e) f) p q
  exact ⟨s,⟨tr G e (sym G a.same),a.1⟩,a.2.1,a.2.2.2,c.2.2.2⟩

theorem infinite (h : Many (Pred l z)) : Infinite z := by
  intro d
  obtain ⟨t,o,p⟩ := h d
  exact ⟨t,sym G p.same,p.1,o⟩

/-- The exit is selected before the target. Only the path from s
to the selected predecessor has to respect the larger deletion. -/
theorem hit (p : Periodic s) (r : Exit x l s)
    (e : Same G x z) (b : Many (Pred l z)) : Pred l z s := by
  obtain ⟨d,u⟩ := r.2
  obtain ⟨t,i,h⟩ := b d
  exact ⟨p,r.1,h.2.2.1,(u _ i (tr G e (sym G h.same)) h.1).trans h.2.2.2⟩

theorem many (h : EscapeCondition) : InfiniteIntersection := by
  intro l z w e a b d
  obtain ⟨s,_,p,r⟩ := h z (infinite a) (l ++ d)
  have m : Exit z l s := r.weaken fun _ i => List.mem_append.mpr (.inl i)
  exact ⟨s,fun i => r.1 (List.mem_append.mpr (.inr i)),hit p m (refl G _) a,hit p m e b⟩

theorem one (h : InfiniteIntersection) : Intersection := by
  intro l z w e a b
  obtain ⟨t,_,p⟩ := h l z w e a b []
  exact ⟨t,p⟩

theorem criterion : EscapeCondition ↔ Intersection :=
  ⟨fun h => one (many h),escape⟩

theorem unbounded : EscapeCondition ↔ InfiniteIntersection :=
  ⟨many,fun h => escape (one h)⟩

theorem sufficient (h : Intersection) : ProtectBeta.Goal :=
  Ends.sufficient (escape h)

end FrontierResearch.Sources
