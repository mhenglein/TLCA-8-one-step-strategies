import FrontierResearch.ProperLift

/-! A path can stutter. Only a disagreement at a changing step
requires a decision between two distinct changing contractions. -/
namespace FrontierResearch.Proper
open Beta Strategy Enumeration Cofinal Strict DirectedBeta Diagonal Eff ProtectBeta
open RedirectCore (iterate_add)

variable (h : Machine) {x y : Tm}

def Agrees := ∀ x y, Closed x → Closed y → Converts x y →
  RecurrentTerm x → RecurrentTerm y → Fork x → Fork y → Intersect h.f x y

theorem forced (r : Multi x y) :
    (∃ i, atN h x i = y) ∨ ∃ i, Fork (atN h x i) := by
  have path := toPath r
  clear r
  induction path with
  | nil => exact .inl ⟨0,rfl⟩
  | @cons a b _ e _ ih =>
    by_cases eq : b = a
    · subst b; exact ih
    have ab : Changes a b := ⟨(mem_steps_iff_step _ _).mp e,eq⟩
    by_cases same : run h a = b
    · have m (i) : atN h a (i+1) = atN h b i := by
        rw [Nat.add_comm,atN,iterate_add]
        exact congrArg (fun t => atN h t i) same
      rcases ih with ⟨i,k⟩|⟨i,k⟩
      · exact .inl ⟨_,(m i).trans k⟩
      exact .inr ⟨i+1,(m i).symm ▸ k⟩
    exact .inr ⟨0,_,_,(step h a).1.resolve_left (fun d => d.1 _ ab),ab,same⟩

theorem reaches {x y} (a : RecurrentTerm y) (p : Converts x y) : Multi x y := by
  obtain ⟨z,r,t⟩ := joined p
  exact Strategy.trans r (a _ t)

theorem share (m : Agrees h) (p : Converts x y) (rx : RecurrentTerm x)
    (ry : RecurrentTerm y) (a : Fork x) (b : Fork y) : Intersect (run h) x y := by
  have xy := reaches ry p
  have eq := sameNeed rx xy
  have e : Converts (closeN x (need x)) (closeN y (need y)) := by
    rw [eq]; exact converted (liftPath _ xy)
  obtain ⟨i,j,w⟩ := m _ _ (closed x) (closed y) e
    (liftReturn _ rx) (liftReturn _ ry) (liftFork _ a) (liftFork _ b)
  rw [← commute h (stableReturn h rx) i,← commute h (stableReturn h ry) j,eq] at w
  exact ⟨i,j,inject w⟩

theorem inherits (r : RecurrentTerm x) (p : Multi x y) : RecurrentTerm y :=
  fun _ q => Strategy.trans (r _ (Strategy.trans p q)) p

theorem meet (m : Agrees h) (p : Converts x y) (rx : RecurrentTerm x)
    (ry : RecurrentTerm y) : Intersect (run h) x y := by
  rcases forced h (reaches ry p) with ⟨i,e⟩|⟨i,a⟩
  · exact ⟨i,0,e⟩
  rcases forced h (reaches rx (graph.reverse p)) with ⟨j,e⟩|⟨j,b⟩
  · exact ⟨0,j,e.symm⟩
  have s := red h x i
  have t := red h y j
  obtain ⟨u,v,w⟩ := share h m ((graph.reverse (converted s)).trans (p.trans (converted t)))
    (inherits rx s) (inherits ry t) a b
  exact ⟨i+u,j+v,by rw [iterate_add,iterate_add]; exact w⟩

theorem unrestricted (a : Restricted) : Tail.Core := by
  obtain ⟨f,e,l,d,m⟩ := a
  let r := Machine.mk f l d
  exact ⟨run r,runCode r e,legal r,catches r,fun _ _ p x y _ _ => meet r m p x y⟩

/-- No behavioral constraint on open terms. Both test inputs must be
closed recurrent forks with two distinct reducts other than the source. -/
theorem equivalence : Goal ↔ Restricted :=
  ⟨forward,fun r => Tail.equivalence.mpr (unrestricted r)⟩

end FrontierResearch.Proper
