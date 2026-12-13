import FrontierResearch.ProperJoin

/-! One change per move. An unbounded counter in a separate component
eliminates recurrence in the smaller directed relation. -/
namespace FrontierResearch.Clock
open Beta Strategy Enumeration Cofinal Eff

abbrev State := Tm × Nat
def next (x : State) := (x.1,x.2+1) :: (steps x.1).map fun y => (y,x.2)
abbrev Edge (x y : State) := y ∈ next x
variable {x y z : State}

theorem moves (x y : State) : Edge x y ↔
    (y.1 = x.1 ∧ y.2 = x.2+1) ∨ (Step x.1 y.1 ∧ y.2 = x.2) := by
  obtain ⟨a,i⟩ := x
  obtain ⟨b,j⟩ := y
  simp [Edge,next,mem_steps_iff_step]
  grind

theorem components (r : Path Edge x y) : Multi x.1 y.1 ∧ x.2 ≤ y.2 := by
  induction r with
  | nil => exact ⟨.refl _,Nat.le_refl _⟩
  | cons e _ ih =>
    obtain ⟨a,b⟩ := ih
    rcases (moves _ _).mp e with ⟨p,k⟩|⟨p,k⟩
    · exact ⟨p ▸ a,by omega⟩
    exact ⟨Strategy.trans (.tail (.refl _) p) a,by omega⟩

theorem combine (r : Multi x.1 y.1) (e : x.2 ≤ y.2) : Path Edge x y := by
  have first {u v : Tm} (i : Nat) (p : Multi u v) : Path Edge (u,i) (v,i) := by
    induction p with
    | refl => exact .nil _
    | tail _ s ih => exact ih.trans (.one ((moves _ _).mpr (.inr ⟨s,rfl⟩)))
  have second {i j : Nat} (u : Tm) (p : i ≤ j) : Path Edge (u,i) (u,j) := by
    induction p with
    | refl => exact .nil _
    | step h ih => exact ih.trans (.one List.mem_cons_self)
  exact (first x.2 r).trans (second y.1 e)

def system : System State where
  next := next
  dev x := (star x.1,x.2+1)
  develops x := combine (ofPath (betaSystem.develops x.1)) (Nat.le_succ _)
  project u v w m r := by
    obtain ⟨p,k⟩ := components r
    have h : Par u.1 v.1 ∧ v.2 ≤ u.2+1 := by
      rcases m with e|rfl
      · rcases (moves _ _).mp e with ⟨a,b⟩|⟨a,b⟩
        · exact ⟨a.symm ▸ par_refl _,by omega⟩
        exact ⟨step_imp_par a,by omega⟩
      exact ⟨par_star (par_refl _),Nat.le_refl _⟩
    exact combine (project h.1 p) (Nat.le_trans h.2 (Nat.succ_le_succ k))

theorem escape (s : State) : Escape.Escapes system s := by
  intro u _
  refine ⟨(u.1,u.2+1),.one List.mem_cons_self,?_⟩
  exact fun r => Nat.not_succ_le_self _ (components r).2

theorem development : Development system := by
  have t := C.id State
  have a := t.fst.stepList.map (g := fun x u => (u,x.2))
    ((C.arg code Tm).pair (t.snd.carry Tm))
  exact ⟨(t.fst.pair t.snd.succ).cons a,t.fst.develop.pair t.snd.succ⟩

structure Plan where
  f : State → State
  effective : C code f
  legal : ∀ s, Edge s (f s)
  meet : ∀ s t, Converts s.1 t.1 →
    ∃ i j, System.iterate f s i = System.iterate f t j

theorem possible : Nonempty Plan := by
  obtain ⟨f,⟨F,h,e⟩,l,m⟩ := StrictSchedule.simple (g := system)
    (fun x => .inl (escape x)) development (Covered.termsCover.prod Covered.nums)
    (fun n => ⟨_,pairOnto n⟩)
  refine ⟨⟨f,C.ofCode _ (((C.input code).unary h).congr e),?_,?_⟩⟩
  · intro u
    exact (l u).resolve_left (fun a => by simp [system,next] at a)
  intro u v k
  obtain ⟨z,p,q⟩ := joined k
  exact m u v ⟨(z,max u.2 v.2),combine p (Nat.le_max_left _ _),combine q (Nat.le_max_right _ _)⟩

end FrontierResearch.Clock
