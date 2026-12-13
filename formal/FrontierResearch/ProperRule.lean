import FrontierResearch.TailProgram

/-! Removing stationary choices never loses an orbit point. -/
namespace FrontierResearch.Proper
open Beta Strategy Enumeration Cofinal Strict DirectedBeta ProtectBeta Eff Diagonal

def Changes (x y : Tm) := Step x y ∧ y ≠ x
def Fork (x : Tm) := ∃ y z, Changes x y ∧ Changes x z ∧ y ≠ z
def Acts (f : Tm → Tm) (x : Tm) :=
  ((∀ y, ¬ Changes x y) ∧ f x = x) ∨ Changes x (f x)
def Demand (f : Tm → Tm) (x : Tm) :=
  ∃ i, Multi (star x) (System.iterate f x i)

def Restricted := ∃ f, EffectiveStrategy f ∧
  (∀ x, Closed x → Acts f x) ∧ (∀ x, Closed x → Demand f x) ∧
  ∀ x y, Closed x → Closed y → Converts x y → RecurrentTerm x → RecurrentTerm y →
    Fork x → Fork y → Intersect f x y

variable {f : Tm → Tm} {x y : Tm}

theorem legalAt (a : Acts f x) : ((∀ y, ¬ Step x y) ∧ f x = x) ∨ Step x (f x) := by
  rcases a with ⟨u,e⟩|m
  · by_cases r : Step x x
    · exact .inr (e.symm ▸ r : Step x (f x))
    exact .inl ⟨fun y s => u y ⟨s,fun k => r (k ▸ s)⟩,e⟩
  exact .inr m.1

def other (x : Tm) :=
  ((steps x).find? fun y => !decide (y = x)).getD x

def repair (f : Tm → Tm) (x : Tm) := if f x = x then other x else f x

theorem moves (l : Legal f) (x) : Acts (repair f) x := by
  unfold Acts repair
  split
  · unfold other
    cases k : (steps x).find? (fun y => !decide (y = x)) with
    | none =>
      refine .inl ⟨fun y s => List.find?_eq_none.mp k y
        ((mem_steps_iff_step _ _).mpr s.1) ?_,rfl⟩
      simp [s.2]
    | some y =>
      have h := List.find?_some k
      exact .inr ⟨(mem_steps_iff_step _ _).mp (List.mem_of_find?_eq_some k),by simpa using h⟩
  · rename_i n
    exact .inr ⟨(l x).resolve_left (fun k => n k.2),n⟩

theorem kept (f) (x i) : ∃ j, System.iterate (repair f) x j = System.iterate f x i := by
  induction i with
  | zero => exact ⟨0,rfl⟩
  | succ i ih =>
    obtain ⟨j,r⟩ := ih
    by_cases e : f (System.iterate f x i) = System.iterate f x i
    · exact ⟨j,r.trans e.symm⟩
    exact ⟨j+1,by rw [System.iterate,r,System.iterate,repair,if_neg e]⟩

theorem meetings (a : Intersect f x y) : Intersect (repair f) x y := by
  obtain ⟨i,j,r⟩ := a
  obtain ⟨k,b⟩ := kept f x i
  obtain ⟨l,c⟩ := kept f y j
  exact ⟨k,l,b.trans (r.trans c.symm)⟩

theorem effective (e : EffectiveStrategy f) : EffectiveStrategy (repair f) := by
  have u := C.id Tm
  have a := effective_iff.mp e
  have s := u.stepList.find? (g := fun i y => !decide (y = i))
    ((C.arg code Tm).eq (u.carry _)).not
  apply effective_iff.mpr
  exact ((a.eq u).cond (s.getD u) a).congr fun x => by simp [repair,other]

theorem forward (h : Goal) : Restricted := by
  obtain ⟨f,e,l,m⟩ := h
  refine ⟨repair f,effective e,fun x _ => moves l x,?_,fun x y _ _ c _ _ _ _ => meetings (m x y c)⟩
  intro x _
  exact necessary (fun t => legalAt (moves l t)) (fun a b c => meetings (m a b c))
    x _ (ofPath (betaSystem.develops x))

end FrontierResearch.Proper
