import FrontierResearch.ProperScope

/-! Run a closed strategy under the least closing prefix. After a
finite number of drops in the prefix, the orbits commute exactly. -/
namespace FrontierResearch.Proper
open Beta Strategy Enumeration Cofinal Strict DirectedBeta Diagonal Eff
open RedirectCore (iterate_add)

structure Machine where
  f : Tm → Tm
  acts : ∀ x, Closed x → Acts f x
  serves : ∀ x, Closed x → Demand f x

variable (h : Machine) {x y z : Tm}

def run (x : Tm) := dropN (h.f (closeN x (need x))) (need x)

theorem runCode (e : EffectiveStrategy h.f) : EffectiveStrategy (run h) :=
  effective_iff.mpr (C.orbit bodyCode ((effective_iff.mp e).eval
    (C.orbit (C.id Tm).tmLam (C.id Tm) needCode)) needCode)

theorem step (x : Tm) : Acts (run h) x ∧
    closeN (run h x) (need x) = h.f (closeN x (need x)) := by
  rcases h.acts _ (closed x) with ⟨a,b⟩|⟨r,d⟩
  · have e : run h x = x := by rw [run,b,peel]
    refine ⟨.inl ⟨?_,e⟩,by rw [e,b]⟩
    exact fun y s => a _ ⟨liftStep _ s.1,fun k => s.2 (inject k)⟩
  obtain ⟨y,eq,s⟩ := lowerStep r
  have v : run h x = y := by rw [run,eq,peel]
  refine ⟨.inr ?_,by rw [eq,v]⟩
  rw [v]
  exact ⟨s,fun k => d (by rw [eq,k])⟩

theorem legal : Legal (run h) := fun x => legalAt (step h x).1

abbrev atN (x : Tm) (n : Nat) := System.iterate (run h) x n
def Stable (x : Tm) := ∀ i, need (atN h x i) = need x

theorem red (x i) : Multi x (atN h x i) := orbitRed (legal h) x i

theorem stabilize (x : Tm) : ∃ i, Stable h (atN h x i) := by
  by_cases a : ∃ j, need (atN h x j) < need x
  · obtain ⟨j,k⟩ := a
    obtain ⟨i,m⟩ := stabilize (atN h x j)
    refine ⟨j+i,?_⟩
    unfold atN
    rw [iterate_add]
    exact m
  exact ⟨0,fun i => Nat.le_antisymm (cheaper (red h x i))
    (Nat.le_of_not_lt fun l => a ⟨i,l⟩)⟩
termination_by need x

theorem stableReturn (r : RecurrentTerm x) : Stable h x :=
  fun i => sameNeed r (red h x i)

theorem commute (a : Stable h x) (i) :
    closeN (atN h x i) (need x) = System.iterate h.f (closeN x (need x)) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have m := (step h (atN h x i)).2
    rw [a i,ih] at m
    exact m

/-- The local development obligation implies cofinality for every
closed start. Every intermediate point in this induction is closed. -/
theorem closedCatch (c : Closed x) (p : Multi x y) :
    ∃ i, Multi y (System.iterate h.f x i) := by
  induction p with
  | refl => exact ⟨0,.refl _⟩
  | @tail u v xu uv ih =>
    obtain ⟨i,ui⟩ := ih
    have cl : Closed (System.iterate h.f x i) := by
      apply (least _ _).mpr
      exact Nat.le_trans (cheaper (Strategy.trans xu ui)) ((least _ _).mp c)
    obtain ⟨j,z⟩ := h.serves _ cl
    exact ⟨i+j,by rw [iterate_add]; exact Strategy.trans (project (step_imp_par uv) ui) z⟩

theorem catches : Catches (run h) := by
  intro x y r
  obtain ⟨i,a⟩ := stabilize h x
  obtain ⟨t,p,q⟩ := joined ((graph.reverse (converted (red h x i))).trans (converted r))
  obtain ⟨j,k⟩ := closedCatch h (closed _) (liftPath _ p)
  rw [← commute h a j] at k
  exact ⟨i+j,by rw [iterate_add]; exact Strategy.trans q (lower k)⟩

end FrontierResearch.Proper
