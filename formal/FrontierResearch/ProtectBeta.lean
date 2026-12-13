import FrontierResearch.ProtectBall
import FrontierResearch.DirectedBeta

/-! For every total recursive budget there is one total recursive
contraction map. Only distant recurrent forks can still cause a miss. -/
namespace FrontierResearch.ProtectBeta
open Cofinal Protect Beta Strategy Enumeration Eff Strict DirectedBeta DirectedReturn

def Branch (x : Tm) := ∃ v w, Step x v ∧ Step x w ∧ v ≠ w

def Hard (b : Tm → Tm → Nat) (x : Tm) :=
  ∃ u v, Multi x u ∧ Multi x v ∧ RecurrentTerm u ∧ RecurrentTerm v ∧
    Branch u ∧ Branch v ∧ u ≠ v ∧
    ∀ z, z ∈ ball betaSystem u (b u v) → z ∉ ball betaSystem v (b u v)

theorem branch {x} (h : Fork betaSystem x) : Branch x := by
  obtain ⟨u,v,a,c,n⟩ := h
  exact ⟨u,v,(mem_steps_iff_step _ _).mp a,(mem_steps_iff_step _ _).mp c,n⟩

theorem hard {b x} (e : Gap (near betaSystem b) x) : Hard b x := by
  obtain ⟨u,v,xu,xv,⟨r,j⟩,⟨s,k⟩,h⟩ := e
  have sep (z) (a : z ∈ ball betaSystem u (b u v)) (c : z ∈ ball betaSystem v (b u v)) :
      False := by
    have yes : (near betaSystem b).close u v = true :=
      List.any_eq_true.mpr ⟨z,a,decide_eq_true c⟩
    simp [yes] at h
  refine ⟨u,v,ofPath xu,ofPath xv,(certificate u).mpr (ofPath r),
    (certificate v).mpr (ofPath s),branch j,branch k,?_,sep⟩
  intro eq
  subst v
  exact sep _ (center _ _ _) (center _ _ _)

theorem controlled (b : Tm → Tm → Nat) (budget : Budget b) :
    ∃ f, EffectiveStrategy f ∧ Legal f ∧ Catches f ∧
      ∀ x y, Converts x y → Intersect f x y ∨ Hard b x := by
  have dev : Development betaSystem := ⟨syntaxOps.steps,syntaxOps.star⟩
  obtain ⟨f,h,l,c,m⟩ := Protect.strategy (effectiveNear _ dev budget) dev
    Covered.termsCover TreeCode.onto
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
    exact (m x y ⟨z,toPath u,toPath v⟩).imp_right hard

/-- If a terminal set of at most n vertices is reachable, the n-test
cannot miss a recurrent pair. No discovery of the set is required. -/
def Small (n : Nat) (x : Tm) :=
  ∃ t l, Multi x t ∧ RecurrentTerm t ∧ List.length l ≤ n ∧ ∀ u, Multi t u → u ∈ l

theorem small {x n} (s : Small n x) : ¬ Hard (fun _ _ => n) x := by
  obtain ⟨t,l,xt,rt,len,mem⟩ := s
  rintro ⟨u,v,xu,xv,ru,rv,_,_,_,sep⟩
  have ut := betaSystem.join (toPath xu) (toPath xt)
  have uv := betaSystem.join (toPath xu) (toPath xv)
  have tu := reaches betaSystem ((recurrent u).mp ru) (sym _ ut)
  have r := reaches betaSystem ((recurrent v).mp rv) uv
  have k := finiteBall betaSystem l r fun _ e => mem _ (ofPath (tu.trans e))
  exact sep v (grow _ len k) (center _ _ _)

theorem bounded (n : Nat) :
    ∃ f, EffectiveStrategy f ∧ Legal f ∧ Catches f ∧
      ∀ x y, Converts x y → (¬ Complex x ∨ Small n x) → Intersect f x y := by
  obtain ⟨f,h,l,c,m⟩ := controlled (fun _ _ => n) fun _ _ => C.const _ _
  refine ⟨f,h,l,c,?_⟩
  intro x y p s
  refine (m x y p).resolve_right ?_
  rcases s with free|few
  · rintro ⟨u,v,xu,xv,r,_,⟨j,k,a,b,ne⟩,_⟩
    by_cases e : j = u
    · exact free ⟨u,k,xu,r,b,fun h => ne (e.trans h.symm)⟩
    exact free ⟨u,j,xu,r,a,e⟩
  exact small few

/-- The four-term closed counterexample to the old rule is protected. -/
theorem fourControl :
    ∃ f, EffectiveStrategy f ∧ Legal f ∧ Catches f ∧
      ∀ x y, Converts x X → Converts y X → Intersect f x y := by
  obtain ⟨f,h,l,c,m⟩ := bounded 4
  refine ⟨f,h,l,c,?_⟩
  intro x y a b
  have r : RecurrentTerm X := fun _ e => returns (toCone (by simp [cone]) e)
  obtain ⟨w,xw,Xw⟩ := joined a
  exact m x y (a.trans (graph.reverse b)) (.inr
    ⟨X,cone,Strategy.trans xw (r _ Xw),r,by decide,fun _ => toCone (by simp [cone])⟩)

/-- The family formulation of Budget includes every total recursive
binary function on the actual codes of the two terms. -/
theorem numerical (b : Nat → Nat → Nat) (hb : Recursive.Binary b) :
    ∃ f, EffectiveStrategy f ∧ Legal f ∧ Catches f ∧
      ∀ x y, Converts x y → Intersect f x y ∨
        Hard (fun u v => b (TreeCode.encode u) (TreeCode.encode v)) x :=
  controlled _ (fun hu hv => hu.num.binary hv.num hb)

def Goal := ∃ f, EffectiveStrategy f ∧ Legal f ∧
  ∀ x y, Converts x y → Intersect f x y

/-- A negative solution would force arbitrarily hard recurrent forks.
This implication alone does not assert a negative solution. -/
theorem requiredForRefutation (no : ¬ Goal) (b : Nat → Nat → Nat)
    (hb : Recursive.Binary b) :
    ∃ u v, RecurrentTerm u ∧ RecurrentTerm v ∧ Branch u ∧ Branch v ∧
      u ≠ v ∧ Converts u v ∧
        ∀ z, z ∈ ball betaSystem u (b (TreeCode.encode u) (TreeCode.encode v)) →
          z ∉ ball betaSystem v (b (TreeCode.encode u) (TreeCode.encode v)) := by
  obtain ⟨f,h,l,_,m⟩ := numerical b hb
  apply Classical.byContradiction
  intro n
  refine no ⟨f,h,l,?_⟩
  intro x y p
  refine (m x y p).resolve_right ?_
  rintro ⟨u,v,xu,xv,r,t,a,c,j,k⟩
  exact n ⟨u,v,r,t,a,c,j,(graph.reverse (converted xu)).trans (converted xv),k⟩

end FrontierResearch.ProtectBeta
