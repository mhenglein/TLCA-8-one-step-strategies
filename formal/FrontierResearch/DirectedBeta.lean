import FrontierResearch.DirectedReturn
import FrontierResearch.StrictExamples

/-! A single recursive contraction f, with no promise on the input. Only
the conclusion about a meeting can have a recurrent exception. -/
namespace FrontierResearch.DirectedBeta
open Beta Strategy Enumeration Eff Cofinal Strict DirectedReturn

def RecurrentTerm (t : Tm) := ∀ u, Multi t u → Multi u t

theorem recurrent (t : Tm) :
    RecurrentTerm t ↔ Recurrent betaSystem t :=
  ⟨fun h _ e => toPath (h _ (ofPath e)),fun h _ e => ofPath (h _ (toPath e))⟩

theorem certificate (t : Tm) :
    RecurrentTerm t ↔ Multi (star t) t := by
  rw [recurrent,recurrent_iff]
  exact ⟨ofPath,toPath⟩

def Complex (x : Tm) := ∃ t u, Multi x t ∧ RecurrentTerm t ∧ Step t u ∧ u ≠ t

theorem complex_iff (x : Tm) : Complex x ↔ Obstruction betaSystem x := by
  constructor
  · rintro ⟨t,u,p,r,e,k⟩
    exact ⟨t,toPath p,toPath ((certificate t).mp r),u,(mem_steps_iff_step _ _).mpr e,k⟩
  · rintro ⟨t,p,r,u,e,k⟩
    exact ⟨t,u,ofPath p,(certificate t).mpr (ofPath r),(mem_steps_iff_step _ _).mp e,k⟩

theorem transfer {x y : Tm} (p : Converts x y) (h : Complex x) : Complex y := by
  obtain ⟨t,u,xt,r,e,k⟩ := h
  obtain ⟨w,yw,tw⟩ := joined ((graph.reverse p).trans (converted xt))
  exact ⟨t,u,Strategy.trans yw (r w tw),r,e,k⟩

theorem uniform :
    ∃ f, EffectiveStrategy f ∧ Legal f ∧ Catches f ∧
      ∀ x y, Converts x y → Intersect f x y ∨ Complex x := by
  obtain ⟨f,h,l,c,m⟩ := DirectedReturn.uniform betaSystem syntaxCover
    ⟨syntaxOps.steps,syntaxOps.star⟩ Covered.termsCover TreeCode.onto
  refine ⟨f,h,?_,?_,?_⟩
  · intro x
    rcases l x with ⟨e,s⟩|e
    · change steps x = [] at e
      exact .inl ⟨fun y hy => List.not_mem_nil (e ▸ (mem_steps_iff_step x y).mpr hy),s⟩
    exact .inr ((mem_steps_iff_step _ _).mp e)
  · intro x y e
    obtain ⟨n,r⟩ := c x y (toPath e)
    exact ⟨n,ofPath r⟩
  · intro x y h
    obtain ⟨z,u,v⟩ := joined h
    exact (m x y ⟨z,toPath u,toPath v⟩).imp_right (complex_iff x).mpr

theorem growing : ¬ Complex Diagonal.B :=
  fun h => (simple_iff betaSystem).mp (.inl StrictExamples.escapesB)
    ((complex_iff _).mp h)

theorem singleton {x : Tm} (h : ∀ u, Multi x u → u = x) : ¬ Complex x :=
  fun p => (simple_iff betaSystem).mp (.inr ⟨x,.nil _,fun _ e => h _ (ofPath e)⟩)
    ((complex_iff _).mp p)

theorem loop : ¬ Complex Controls.omega := by
  apply singleton
  intro u p
  induction p with
  | refl => rfl
  | tail _ e ih =>
    subst_vars
    have s : steps Controls.omega = [Controls.omega] := rfl
    exact List.mem_singleton.mp (s ▸ (mem_steps_iff_step _ _).mpr e)

theorem exception : Complex X := by
  have r : RecurrentTerm X := fun _ e => returns (toCone (by simp [cone]) e)
  exact ⟨X,Y,.refl _,r,xy,by decide⟩

/-- The same program handles the whole growing class, including the
hard inputs from the diagonal argument. -/
theorem unbounded :
    ∃ f, EffectiveStrategy f ∧ Legal f ∧ Catches f ∧
    ∀ b, Recursive.Unary b → ∃ x, Diagonal.Closed x ∧ Converts x Diagonal.B ∧
      Intersect f x Diagonal.B ∧
      ∀ i j, System.iterate f x i = System.iterate f Diagonal.B j →
        b (TreeCode.encode x) < i ∧ b (TreeCode.encode x) < j := by
  obtain ⟨f,ef,l,c,m⟩ := uniform
  refine ⟨f,ef,l,c,?_⟩
  intro b hb
  obtain ⟨x,h,j,w⟩ := noMeetingDeadline f f ef ef b hb
  have p := joinConversion j
  refine ⟨x,h,p,(m _ _ p).resolve_right (fun k => growing (transfer p k)),?_⟩
  intro i k e
  exact w i k _ e rfl (e ▸ orbitRed l x i) (orbitRed l Diagonal.B k)

end FrontierResearch.DirectedBeta
