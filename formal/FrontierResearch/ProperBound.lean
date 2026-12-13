import FrontierResearch.ProperSystem

/-! Keep the original beta balls but require two genuinely changing
successors at each exceptional fork. This is unconditional. -/
namespace FrontierResearch.Proper
open Beta Strategy Enumeration Cofinal Strict Eff DirectedBeta Protect
variable {x y : Tm}

def compareAt (b : Tm → Tm → Nat) : Test system where
  close := (near betaSystem b).close
  self := (near betaSystem b).self
  sound x y k := by
    obtain ⟨z,p,q⟩ := (near betaSystem b).sound _ _ k
    exact ⟨z,compress (ofPath p),compress (ofPath q)⟩

def Hard (b : Tm → Tm → Nat) (x : Tm) :=
  ∃ u v, Multi x u ∧ Multi x v ∧ RecurrentTerm u ∧ RecurrentTerm v ∧
    Fork u ∧ Fork v ∧ u ≠ v ∧
    ∀ z, z ∈ ball betaSystem u (b u v) → z ∉ ball betaSystem v (b u v)

theorem gap {b x} (h : Gap (compareAt b) x) : Hard b x := by
  obtain ⟨u,v,xu,xv,⟨r,a⟩,⟨s,d⟩,n⟩ := h
  have sep (z) (p : z ∈ ball betaSystem u (b u v)) (q : z ∈ ball betaSystem v (b u v)) :
      False := by
    have y : (compareAt b).close u v = true :=
      List.any_eq_true.mpr ⟨z,p,decide_eq_true q⟩
    simp [y] at n
  refine ⟨u,v,expand xu,expand xv,(certificate u).mpr (expand r),
    (certificate v).mpr (expand s),hasFork a,hasFork d,?_,sep⟩
  intro e
  subst v
  exact sep _ (center _ _ _) (center _ _ _)

theorem impliesOld {b x} (h : Hard b x) : ProtectBeta.Hard b x := by
  have one {u} (a : Proper.Fork u) : ProtectBeta.Branch u := by
    obtain ⟨v,w,p,q,e⟩ := a
    exact ⟨v,w,p.1,q.1,e⟩
  obtain ⟨u,v,r,s,a,c,f,g,d⟩ := h
  exact ⟨u,v,r,s,a,c,one f,one g,d⟩

theorem controlled (b : Tm → Tm → Nat) (c : Budget b) :
    ∃ f, EffectiveStrategy f ∧ Legal f ∧ (∀ t, Acts f t) ∧ Catches f ∧
      ∀ x y, Converts x y → Intersect f x y ∨ Hard b x := by
  have e : Effective (compareAt b) := effectiveNear _ Tail.dev c
  obtain ⟨f,a,l,d,m⟩ := Protect.strategy e development Covered.termsCover TreeCode.onto
  refine ⟨f,a,fun t => legalAt (acts f (l t)),fun t => acts f (l t),?_,?_⟩
  · intro x y r
    obtain ⟨i,k⟩ := d _ _ (compress r)
    exact ⟨i,expand k⟩
  intro x y t
  obtain ⟨z,r,s⟩ := joined t
  exact (m x y ⟨z,compress r,compress s⟩).imp_right gap

theorem numerical (b : Nat → Nat → Nat) (c : Recursive.Binary b) :
    ∃ f, EffectiveStrategy f ∧ Legal f ∧ (∀ t, Acts f t) ∧ Catches f ∧
      ∀ x y, Converts x y → Intersect f x y ∨
        Hard (fun u v => b (TreeCode.encode u) (TreeCode.encode v)) x :=
  controlled _ fun u v => u.num.binary v.num c

end FrontierResearch.Proper
