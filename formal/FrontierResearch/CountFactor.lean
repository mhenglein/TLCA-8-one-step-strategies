import FrontierResearch.CountSplit

/-! A step below the weak head spine can be postponed past a head
step at the cost of a parallel step. The number of root steps is
not asserted to be invariant. -/
namespace FrontierResearch.Count
open Beta Tm Cofinal Strategy
variable {x y z u v w a b t : Tm}

theorem commute (e : Inside x y) (r : Head y z) : ∃ t, Head x t ∧ Par t z := by
  induction e generalizing z with
  | var | lam => cases r
  | @app f g a b h k ih =>
    cases r with
    | root =>
      cases h with
      | lam p =>
        refine ⟨_,.root _ _,p.sub (σ := betaSub a) (τ := betaSub b) ?_⟩
        intro i
        cases i with
        | zero => exact k
        | succ => exact .var _
    | left e =>
      obtain ⟨t,r,p⟩ := ih e
      exact ⟨_,.left r,.app p k⟩

theorem pass (p : Par x y) (r : Path Head y z) : Split x z := by
  induction r generalizing x with
  | nil => exact factor p
  | cons h _ ih =>
    obtain ⟨u,k,b⟩ := factor p
    obtain ⟨_,e,q⟩ := commute b h
    obtain ⟨w,v,g⟩ := ih q
    exact ⟨w,k.trans (.cons e v),g⟩

theorem separate (r : Path StepList x y) : ∃ t, Path Head x t ∧ Path Inside t y := by
  induction r with
  | nil => exact ⟨_,.nil _,.nil _⟩
  | cons e _ ih =>
    obtain ⟨u,h,b⟩ := ih
    obtain ⟨v,k,j⟩ := pass (step_imp_par ((mem_steps_iff_step _ _).mp e)) h
    exact ⟨v,k,.cons j b⟩

inductive Inner : Tm → Tm → Prop where
  | lam {b c : Tm} : Step b c → Inner (lam b) (lam c)
  | left {f g a : Tm} : Inner f g → Inner (app f a) (app g a)
  | right {f a b : Tm} : Step a b → Inner (app f a) (app f b)

theorem Inner.step (e : Inner x y) : Step x y := by
  induction e with
  | lam s => exact .lam s
  | left _ ih => exact .appLeft ih
  | right s => exact .appRight s

theorem pathMap (f : Tm → Tm) (d : ∀ {u v}, Step u v → Inner (f u) (f v))
    (p : Multi x y) : Path Inner (f x) (f y) := by
  induction p with
  | refl => exact .nil _
  | tail _ e ih => exact ih.trans (.one (d e))

theorem raise (p : Path Inner x y) (a) : Path Inner (app x a) (app y a) := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (.left e) ih

theorem serialize (h : Inside x y) : Path Inner x y := by
  induction h with
  | var => exact .nil _
  | lam q => exact pathMap lam Inner.lam (par_imp_multi q)
  | app _ q ih => exact (raise ih _).trans (pathMap (app _) Inner.right (par_imp_multi q))

theorem standard (r : Path StepList x y) : ∃ t, Path Head x t ∧ Path Inner t y := by
  obtain ⟨t,h,p⟩ := separate r
  refine ⟨t,h,?_⟩
  clear h r
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact (serialize e).trans ih

end FrontierResearch.Count
