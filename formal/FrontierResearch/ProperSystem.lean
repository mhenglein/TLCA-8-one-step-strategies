import FrontierResearch.ProperJoin

/-! Delete exactly the edges whose endpoints coincide. Finite beta
paths and the complete development still satisfy the projection law. -/
namespace FrontierResearch.Proper
open Beta Strategy Cofinal Strict Eff DirectedBeta
variable {x y : Tm}

def next (x : Tm) := (steps x).flatMap fun y => if y = x then [] else [y]

theorem spec (x y) : y ∈ next x ↔ Changes x y := by
  unfold next
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨z,m,e⟩
    split at e
    · exact (List.not_mem_nil e).elim
    · have r := List.mem_singleton.mp e
      subst y
      exact ⟨(mem_steps_iff_step _ _).mp m,by assumption⟩
  rintro ⟨s,k⟩
  exact ⟨y,(mem_steps_iff_step _ _).mpr s,by simp [k]⟩

abbrev edge (x y : Tm) := y ∈ next x

theorem compress (m : Multi x y) : Path edge x y := by
  induction m with
  | refl => exact .nil _
  | @tail a b _ e ih =>
    by_cases s : b = a
    · exact s.symm ▸ ih
    exact ih.trans (.one ((spec _ _).mpr ⟨e,s⟩))

theorem expand (m : Path edge x y) : Multi x y :=
  ofPath (m.map fun _ _ e => (mem_steps_iff_step _ _).mpr ((spec _ _).mp e).1)

def system : System Tm where
  next := next
  dev := star
  develops x := compress (ofPath (betaSystem.develops x))
  project x y z e p := by
    apply compress
    apply project _ (expand p)
    rcases e with s|rfl
    · exact step_imp_par ((spec _ _).mp s).1
    exact par_star (par_refl _)

theorem development : Development system := by
  refine ⟨?_,syntaxOps.star⟩
  have t := C.arg (code : Tm → Nat) Tm
  have l := C.const (extra (code : Tm → Nat) Tm) ([] : List Tm)
  exact (C.id Tm).stepList.flatMap (g := fun x y => if y = x then [] else [y])
    (((t.eq ((C.id Tm).carry _)).cond l (t.cons l)).congr fun z => by simp)

theorem hasFork (h : Protect.Fork system x) : Fork x := by
  obtain ⟨v,w,a,b,k⟩ := h
  exact ⟨v,w,(spec _ _).mp a,(spec _ _).mp b,k⟩

theorem acts (f : Tm → Tm) (h : (system.next x = [] ∧ f x = x) ∨ system.Edge x (f x)) :
    Acts f x := by
  rcases h with ⟨a,e⟩|m
  · exact .inl ⟨fun y r => List.not_mem_nil (a ▸ (show y ∈ system.next x from
      (spec x y).mpr r) : y ∈ []),e⟩
  exact .inr ((spec _ _).mp m)

end FrontierResearch.Proper
