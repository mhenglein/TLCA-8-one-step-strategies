import FrontierResearch.OriginTriangle

/-! The set of marks can only shrink. Every label that survives
all complete developments survives every finite reduction. -/
namespace FrontierResearch.Origin
open Term
variable {a b u v x y z : Term}

abbrev Mark := Bool × Nat

def marks : Term → List Mark
  | var _ => []
  | app i f t => (false,i)::(marks f ++ marks t)
  | lam i b => (true,i)::marks b

theorem rename (r : Nat → Nat) (x) : marks (ren r x) = marks x := by
  induction x generalizing r with
  | var => rfl
  | lam _ _ h => simp [ren,marks,h]
  | app _ _ _ h k => simp [ren,marks,h,k]

theorem sub {l : List Mark} {σ : Nat → Term} (h : ∀ i, marks (σ i) ⊆ l) (x) :
    marks (subst σ x) ⊆ marks x ++ l := by
  induction x generalizing σ with
  | var i => simpa [marks,subst] using h i
  | lam i b ih =>
    have f : ∀ i, marks (up σ i) ⊆ l := by
      intro i
      cases i with
      | zero => exact List.nil_subset _
      | succ => rw [up,rename]; exact h _
    exact List.cons_subset_cons _ (ih f)
  | app i f a ih jh =>
    refine List.cons_subset_cons _ ?_
    intro c m
    rcases List.mem_append.mp m with j|j
    · rcases List.mem_append.mp (ih h j) with g|g
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl g)))
      exact List.mem_append.mpr (.inr g)
    exact List.mem_append.mpr (by
      rcases List.mem_append.mp (jh h j) with g|g
      · exact .inl (List.mem_append.mpr (.inr g))
      exact .inr g)

theorem betaMarks (b a) : marks (beta b a) ⊆ marks b ++ marks a := by
  apply sub
  intro i
  cases i with
  | zero => exact List.Subset.refl _
  | succ => exact List.nil_subset _

theorem decrease (e : Parallel x y) : marks y ⊆ marks x := by
  induction e with
  | var => exact List.Subset.refl _
  | lam _ h => exact List.cons_subset_cons _ h
  | app _ _ h k =>
    refine List.cons_subset_cons _ ?_
    intro _ m
    exact List.mem_append.mpr ((List.mem_append.mp m).imp (fun a => h a) (fun b => k b))
  | beta _ _ h k =>
    apply (betaMarks _ _).trans
    intro c m
    rcases List.mem_append.mp m with a|a
    · exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inl (List.mem_cons_of_mem _ (h a))))
    exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inr (k a)))

abbrev run := Cofinal.System.iterate dev

theorem track (e : Parallel x y) (n) : Parallel (run x n) (run y n) := by
  induction n with
  | zero => exact e
  | succ _ h => exact triangle (triangle h)

theorem sandwich (e : Parallel x y) (n) :
    marks (run x (n+1)) ⊆ marks (run y n) ∧ marks (run y n) ⊆ marks (run x n) :=
  ⟨decrease (triangle (track e n)),decrease (track e n)⟩

end FrontierResearch.Origin
