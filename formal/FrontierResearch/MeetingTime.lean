import FrontierResearch.Positive

/-! No recursive deadline for reaching an actual common reduct. -/
namespace FrontierResearch
open Beta Diagonal Cofinal RedirectCore Eff

namespace Eff.C
variable {σ : Type} {a n : σ → Nat} {x : σ → Tm}

theorem orbit {f : Tm → Tm} (hf : C code f) (hx : C a x) (hn : C a n) :
    C a (fun i => System.iterate f (x i) (n i)) := by
  refine iter (fun i => System.iterate f (x i)) hx ?_ hn
  exact hf.eval (ofCode (fun z : σ × Nat => System.iterate f (x z.1) z.2)
    (right.rebase right))

theorem maxSize {f : Tm → Tm} (hf : C code f) (hx : C a x) (hn : C a n) :
    C a (fun i => prefixBound size f (x i) (n i)) := by
  let F i := prefixBound size f (x i)
  refine iter F (const _ 0) ?_ hn
  let A (z : σ × Nat) := TreeCode.pair (a z.1) (TreeCode.pair z.2 (code (F z.1 z.2)))
  have old : C A (fun z => F z.1 z.2) := right.rebase right
  have h : C A (fun z => x z.1) := hx.onArgs (r := Prod.fst) left
  have j : C A (fun z => z.2) := left.rebase right
  have now := (hf.orbit h j).tmSize
  exact ((old.le now).cond now old).congr fun z => by
    simp only [decide_eq_true_eq,F,prefixBound]
    split <;> omega

theorem onTrees {f : Tm → Nat} (h : C code f) :
    Recursive.Unary (fun n => f (TreeCode.inverse n)) := by
  apply asUnary
  exact (h.reindex TreeCode.inverse).rebase ((input _).congr
    (fun i => (TreeCode.encode_inverse i).symm))
end Eff.C

/-- Even the earlier of the two indices admits no recursive deadline.
The two orbits may use different programs. The assertion concerns a
common reduct, not a point reached only by expansion. -/
theorem noMeetingDeadline (f g : Tm → Tm)
    (hf : EffectiveStrategy f) (hg : EffectiveStrategy g)
    (b : Nat → Nat) (hb : Recursive.Unary b) :
    ∃ x, Closed x ∧ Join x B ∧ ∀ m n z,
      System.iterate f x m = z → System.iterate g B n = z →
      Multi x z → Multi B z → b (TreeCode.encode x) < m ∧ b (TreeCode.encode x) < n := by
  have k : C code (fun x : Tm => b (TreeCode.encode x) + 1) :=
    ((C.input code).unary hb).succ
  have d := ((effective_iff.mp hf).maxSize (C.id Tm) k).add
    ((effective_iff.mp hg).maxSize (C.const _ B) k)
  obtain ⟨x,c,j,w⟩ := TreeCode.noBound _ d.onTrees
  refine ⟨x,c,j,?_⟩
  intro m n z l r u v
  have gt := w z u v
  rw [TreeCode.inverse_encode] at gt
  constructor
  · apply Nat.lt_of_not_ge
    intro e
    have h := prefixBound_spec size f x (Nat.lt_succ_of_le e)
    rw [l] at h
    exact Nat.not_lt_of_le (Nat.le_trans h (Nat.le_add_right _ _)) gt
  · apply Nat.lt_of_not_ge
    intro e
    have h := prefixBound_spec size g B (Nat.lt_succ_of_le e)
    rw [r] at h
    exact Nat.not_lt_of_le (Nat.le_trans h (Nat.le_add_left _ _)) gt

theorem joinConversion {x y : Tm} (j : Join x y) : Converts x y := by
  obtain ⟨z,l,r⟩ := j
  exact (Enumeration.converted l).trans (Enumeration.graph.reverse (Enumeration.converted r))

/-- Nonvacuity on the actual joining program. There is a successful
meeting on the hard input, and every successful meeting is late. -/
theorem lateMeetings (b : Nat → Nat) (hb : Recursive.Unary b) :
    ∃ x, Closed x ∧ Converts x B ∧
      (∃ m n z, System.iterate Joining.C x m = z ∧ System.iterate Joining.C B n = z ∧
        Multi x z ∧ Multi B z) ∧
      ∀ m n z, System.iterate Joining.C x m = z → System.iterate Joining.C B n = z →
        Multi x z → Multi B z → b (TreeCode.encode x) < m ∧ b (TreeCode.encode x) < n := by
  have h := effectiveStrategies.2.1
  obtain ⟨x,c,j,w⟩ := noMeetingDeadline _ _ h h b hb
  exact ⟨x,c,joinConversion j,Joining.churchRosser (joinConversion j),w⟩

end FrontierResearch
