import FrontierResearch.LayersRead
import FrontierResearch.LayersDepth
import FrontierResearch.LayersDiamond

/-! One extra unit on all links leaves one complete development to do
after any finished normalization. A parallel path can therefore be read
backwards, giving a budget at the corresponding phase of its source. -/
namespace FrontierResearch.Layers
open Beta FrontierResearch.Layers.LT
open Ray (stage)
variable {t u v : Credit} {x y z : Tm} {n k : Nat}

theorem normal_depth (h : normal t) : depth 0 t := by
  simpa only [depth,normal,Nat.le_zero] using h

theorem run (t : Credit) (n : Nat) : Perms t (rep greedy t n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact ih.trans (.one (greedy_perm _))

theorem run_after (h : Perms t u) (p : depth n t) :
    rep greedy t n = rep greedy u n := by
  have q : depth n u := h.snocInd p (fun _ _ _ g e => perm_depth e g)
  exact perm_unique (run t n) (h.trans (run u n)) (greedy_normal p) (greedy_normal q)

theorem inc_perm (h : Perm t u) : Perm (inc t) (inc u) := by
  induction h with
  | var => exact .var _ _
  | lam _ ih => exact .lam ih
  | app _ _ ih jh => exact .app ih jh
  | @beta d q b b' a a' p _ _ ih jh =>
    have add : Hom min min Nat.succ := by intro i j; omega
    have e : Nat.succ (Nat.pred q) = Nat.pred (Nat.succ q) := by cases q <;> simp_all
    unfold inc
    rw [fn_contract add e]
    exact .beta (by omega) ih jh

theorem inc_path (h : Perms t u) : Perms (inc t) (inc u) := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (inc_perm e) ih

theorem run_inc (p : depth n t) :
    rep greedy (inc t) (n+1) = advance (rep greedy t n) := by
  have q := normal_depth (greedy_normal p)
  apply perm_unique (run (inc t) (n+1))
    ((inc_path (run t n)).trans (.one (greedy_perm _)))
  · exact greedy_normal (Depth.increase p)
  · exact Depth.zero (advance_depth q)

theorem run_advance (p : depth n t) :
    rep greedy (advance t) n = advance (rep greedy t n) := by
  rw [← run_inc p,rep_succ]; rfl

/-- All parallel choices on the unlabelled term are permitted after
incrementing the budgets. -/
theorem lift_par (h : Par x y) (e : t.erase = x) :
    ∃ u, Perm (inc t) u ∧ u.erase = y := by
  induction h generalizing t with
  | var =>
    cases t <;> simp only [erase,reduceCtorEq] at e
    exact ⟨_,.var _ _,e⟩
  | lam _ ih =>
    cases t <;> simp only [erase,reduceCtorEq,Tm.lam.injEq] at e
    obtain ⟨_,a,rfl⟩ := ih e
    exact ⟨_,.lam a,rfl⟩
  | app _ _ ih jh =>
    cases t <;> simp only [erase,reduceCtorEq,Tm.app.injEq] at e
    obtain ⟨_,a,rfl⟩ := ih e.1
    obtain ⟨_,b,rfl⟩ := jh e.2
    exact ⟨_,.app a b,rfl⟩
  | beta _ _ ih jh =>
    cases t <;> simp only [erase,reduceCtorEq,Tm.app.injEq] at e
    rename_i d f a
    obtain ⟨ef,ea⟩ := e
    cases f <;> simp only [erase,reduceCtorEq,Tm.lam.injEq] at ef
    obtain ⟨_,p,rfl⟩ := ih ef
    obtain ⟨_,r,rfl⟩ := jh ea
    exact ⟨_,.beta (Nat.zero_lt_succ _) p r,erase_contract _ _ _ _ _ _⟩

theorem region_start (h : y ∈ Sphere.region x (n+1)) :
    ∃ z, Par x z ∧ y ∈ Sphere.region z n := by
  induction n generalizing y with
  | zero =>
    obtain ⟨z,j,p⟩ := Sphere.step.mp h
    have e : z = x := List.mem_singleton.mp j
    exact ⟨y,e ▸ p,Sphere.center _ _⟩
  | succ n ih =>
    obtain ⟨_,j,p⟩ := Sphere.step.mp h
    obtain ⟨z,e,u⟩ := ih j
    exact ⟨z,e,Sphere.step.mpr ⟨_,u,p⟩⟩

/-- The reading of a path with n steps can be normalized in n rounds.
The endpoints are both shifted by n complete developments. -/
theorem budget (h : y ∈ Sphere.region x n) :
    ∃ t : Credit, depth n t ∧ t.erase = stage x n ∧
      (rep greedy t n).erase = stage y n := by
  induction n generalizing x with
  | zero =>
    have e : y = x := List.mem_singleton.mp h
    subst y
    refine ⟨mark 0 x,?_,erase_mark _ _,erase_mark _ _⟩
    clear h
    induction x with
    | var => trivial
    | lam _ ih => exact ih
    | app f a ih jh =>
      refine ⟨?_,ih,jh⟩
      cases f <;> simp [mark,redex]
  | succ n ih =>
    obtain ⟨z,p,g⟩ := region_start h
    obtain ⟨t,f,d,r⟩ := ih g
    obtain ⟨u,s,v⟩ := lift_par (par_star (Ray.tracks p n)) d
    refine ⟨u,perm_depth s (Depth.increase f),v,?_⟩
    rw [← run_after (.one s) (Depth.increase f),run_inc f,advance_erase,r]
    rfl

end FrontierResearch.Layers
