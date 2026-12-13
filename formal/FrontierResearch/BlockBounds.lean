import FrontierResearch.BlockProgram

/-! A radius is tested only on periodic terms. It imposes no bound on
the time needed to reach a periodic term or to serve any input. -/
namespace FrontierResearch.Block
open Beta Strategy Cofinal Protect Tail Eff Enumeration Strict
open StrictSchedule (either)
open Ray (stage targets)

variable {r : Tm → Tm → Nat}

def far (r : Tm → Tm → Nat) (u v : Tm) := (near G r).close u v = false

theorem covers (r) : Covers (far r) := by
  intro u v _ _ h
  exact Bool.eq_false_iff.mpr fun e => h ((near G r).sound _ _ e)

def detector (h : Budget r) : Detector (far r) where
  check u v := Probe.check ((near G r).close u v = false)
  code := fun x y _ => negative (effectiveNear G dev h) x y

def Distant (r : Tm → Tm → Nat) (x : Tm) :=
  ∃ u v, Multi x u ∧ Multi x v ∧ Periodic u ∧ Periodic v ∧ u ≠ v ∧
    ∀ z, z ∈ ball G u (r u v) → z ∉ ball G v (r u v)

theorem distant {x} (h : Flag (far r) x x) : Distant r x := by
  obtain ⟨u,v,xu,xv,f,g,s⟩ := h
  have sep (z) (a : z ∈ ball G u (r u v)) (b : z ∈ ball G v (r u v)) : False := by
    have e : (near G r).close u v = true := List.any_eq_true.mpr ⟨z,a,decide_eq_true b⟩
    exact Bool.noConfusion (e.symm.trans s)
  refine ⟨u,v,ofPath xu,ofPath xv,f,g,?_,sep⟩
  rintro rfl
  exact sep _ (center _ _ _) (center _ _ _)

theorem controlled (h : Budget r) :
    ∃ f, EffectiveStrategy f ∧ Legal f ∧ (∀ t, Proper.Acts f t) ∧ Catches f ∧
      ∀ x y, Converts x y → Intersect f x y ∨ (Distant r x ∧ ¬ Clock.Tagged x) := by
  obtain ⟨f,c,l,a,k,m⟩ := uniform (detector h) (covers _)
  exact ⟨f,c,l,a,k,fun x y e => (m x y e).imp_right fun j => ⟨distant j.1,j.2⟩⟩

theorem numerical (r : Nat → Nat → Nat) (h : Recursive.Binary r) :
    ∃ f, EffectiveStrategy f ∧ Legal f ∧ (∀ t, Proper.Acts f t) ∧ Catches f ∧
      ∀ x y, Converts x y → Intersect f x y ∨
        (Distant (fun u v => r (TreeCode.encode u) (TreeCode.encode v)) x ∧ ¬ Clock.Tagged x) :=
  controlled fun u v => u.num.binary v.num h

end FrontierResearch.Block
