import FrontierResearch.SourcesCriterion

/-! One periodic term works for every eligible target in the class at once.
The extra deletion is respected throughout each outward and return path
inside the construction. It may occur later on the path to a target. -/
namespace FrontierResearch.Sources
open Beta Tm Cofinal Strategy Protect Block Ends
open Tail (G)
open Ray (stage targets)
open Ends.Root (Member)
open Origins (Active)
open Context (Span ClearCycle spread)
variable {x y z w t s : Tm} {n : Nat} {l d : List Tm}

def SafeBall (d : List Tm) (n : Nat) (s : Tm) :=
  s ∉ d ∧ ∀ y, Span n s y → y ∉ d ∧ Avoid d s y ∧ Avoid d y s

theorem safe (p : Periodic s)
    (c : ClearCycle (d.flatMap targets ++ spread (d ++ spread d n) n) s) :
    SafeBall d n s := by
  have a : ClearCycle (d.flatMap targets) s :=
    fun i b => c i (List.mem_append.mpr (.inl b))
  refine ⟨Origins.out (x := s) (a 0),fun y h => ?_⟩
  have b := Sync.turn h
  have e : stage s n ∉ spread (d ++ spread d n) n :=
    fun i => c n (List.mem_append.mpr (.inr i))
  have k := b.outside (Nat.le_refl n) e
  exact ⟨fun i => k (List.mem_append.mpr (.inl i)),
    h.safe (Nat.le_refl n) (fun i => k (List.mem_append.mpr (.inr i))),
    (Origins.relax (b.safe (Nat.le_refl n) e)).trans (Context.cycleBack p a n)⟩

/-- No enumeration of the eligible targets is needed. -/
def Together (x : Tm) :=
  ∀ (l d : List Tm) (n : Nat), ∃ s, Member x s ∧ SafeBall (l ++ d) n s ∧
    ∀ z, Same G x z → Many (Pred l z) → Pred l z s

theorem simultaneous (a : EscapeAt x) : Together x := by
  intro l d n
  let k := l ++ d
  let f := k.flatMap targets ++ spread (k ++ spread k n) n
  have m : Most x (ClearCycle f) :=
    (Context.clearMost f).imp fun _ h _ p => h p
  obtain ⟨s,e,p,r,b⟩ := Ends.choose a l m
  exact ⟨s,⟨e,p⟩,safe p b,fun _ u h => hit p r u h⟩

theorem global : EscapeCondition ↔ ∀ x, Infinite x → Together x := by
  refine ⟨fun e x i => simultaneous (e x i),fun h => escape ?_⟩
  intro l z w e a b
  obtain ⟨s,_,_,q⟩ := h z (infinite a) l [] 0
  exact ⟨s,q z (refl G _) a,q w e b⟩

end FrontierResearch.Sources
