import FrontierResearch.SeparatorLift

/-! In a possible obstruction each final approach to the source of
the missing step is short in size or exposes the contracted function.
A transported step and all its erasures stay above the cut. -/
namespace FrontierResearch.Separator
open Beta Tm Cofinal Strategy Protect Block Ends
open Diagonal (size)
open Tail (G)
variable {x y z u v a b s t : Tm}
local infixl:70 " ⬝ " => Tm.app
variable {n : Nat} {d : List (Tm × Tm)}

theorem downhill (p : Path Erase x y) (h : n < size y) :
    n < size x ∧ Context.High (n+1) x y := by
  induction p with
  | nil => exact ⟨h,.nil _⟩
  | cons e _ ih =>
    obtain ⟨g,r⟩ := ih h
    have k := e.smaller
    have j : n < size _ := Nat.lt_of_lt_of_le g (Nat.le_trans (Nat.le_add_right _ _) k)
    exact ⟨j,.cons ⟨Ray.edge e.step,j⟩ r⟩

theorem bypass (c : Cut n d) (k : Rise n a b) (e : Erase u a)
    (h : ¬ Exposes u a b) : Way n d u b := by
  obtain ⟨v,g,r⟩ := (transport e k.2.2.1).resolve_left h
  have w := e.smaller
  have j : n < size u := by have := k.2.1; omega
  exact strictPath c (.cons ⟨Ray.edge g,j⟩ (downhill r k.2.2.2).2)

def Entry (n : Nat) (d : List (Tm × Tm)) (s a b : Tm) :=
  ∀ u, Way n d s u → Step u a →
    (size u ≤ n + 3 ∧ ¬ Erase u a) ∨ Exposes u a b

theorem entry (c : Cut n d) (k : Rise n a b) (h : ¬ Way n d s b) : Entry n d s a b := by
  intro u r e
  by_cases p : Exposes u a b
  · exact .inr p
  have j : ¬ Erase u a := fun f => h (r.trans (bypass c k f p))
  exact .inl ⟨Nat.le_of_not_gt (fun q => j (steep e (by rwa [k.2.1]))),j⟩

def EntryTest :=
  ∀ (n : Nat) (d : List (Tm × Tm)) (a b s t : Tm), Cut n d →
    (a,b) ∈ d → Copies a b → Large n s → Large n t →
    Way n d s a → Way n d b t → ¬ Way n d a b → Entry n d s a b → Common n d s t

theorem reduce (h : EntryTest) : Test := by
  intro n d a b s t c i k p q r v w
  by_cases l : Way n d s b
  · exact largePath c p (l.trans v)
  exact h _ _ _ _ _ _ c i k p q r v w (entry c (c _ i) l)

theorem entryCriterion : EscapeCondition ↔ EntryTest :=
  ⟨fun e n d a b s t c i k p q r v w _ => required e n d a b s t c i k p q r v w,
    fun h => escape (reduce h)⟩

theorem strategy (h : EntryTest) : ProtectBeta.Goal :=
  sufficient (reduce h)

end FrontierResearch.Separator
