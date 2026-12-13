import FrontierResearch.ProperLimits

/-! Even radius zero gains a class. Each of its terms is a fork for
the original edge relation and has only one changing contraction. -/
namespace FrontierResearch.Proper.Examples
open Beta Tm Strategy Strict Diagonal DirectedBeta Eff
open Controls (I omega)
local infixl:70 " ⬝ " => Tm.app

def R := lam (lam (var 0 ⬝ var 1 ⬝ var 1))
def tag (t : Tm) := lam (var 0 ⬝ omega ⬝ t)
def a := tag (R ⬝ R ⬝ R)
def b := tag (lam (var 0 ⬝ R ⬝ R) ⬝ R)

theorem graph : steps a = [a,b] ∧ steps b = [b,a] := ⟨rfl,rfl⟩
theorem closed : Closed a ∧ Closed b := by
  letI := ClosedVariants.Restricted.closedDec 0 a
  letI := ClosedVariants.Restricted.closedDec 0 b
  decide

theorem left : Step a b := (mem_steps_iff_step _ _).mp (by rw [graph.1]; simp)
theorem right : Step b a := (mem_steps_iff_step _ _).mp (by rw [graph.2]; simp)

theorem two {x} (h : Multi a x) : x = a ∨ x = b := by
  induction h with
  | refl => exact .inl rfl
  | tail _ e ih =>
    have m := (mem_steps_iff_step _ _).mpr e
    rcases ih with rfl|rfl
    · simpa [graph.1] using m
    simpa [graph.2,or_comm] using m

theorem old : ProtectBeta.Hard (fun _ _ => 0) a := by
  have ab : Multi a b := .tail (.refl _) left
  have r : RecurrentTerm a := by
    intro t h
    rcases two h with rfl|rfl
    · exact .refl _
    exact .tail (.refl _) right
  have n : a ≠ b := by decide
  have p : Step a a := (mem_steps_iff_step _ _).mp (by rw [graph.1]; simp)
  have q : Step b b := (mem_steps_iff_step _ _).mp (by rw [graph.2]; simp)
  refine ⟨a,b,.refl _,ab,r,inherits r ab,⟨a,b,p,left,n⟩,⟨a,b,right,q,n⟩,n,?_⟩
  exact fun z h k => n ((List.mem_singleton.mp h).symm.trans (List.mem_singleton.mp k))

theorem only {x y} (e : steps x = [x,y]) : ¬ Fork x := by
  have one {z} (p : Changes x z) : z = y := by
    have m := (mem_steps_iff_step _ _).mpr p.1
    rw [e] at m
    exact List.mem_singleton.mp ((List.mem_cons.mp m).resolve_left p.2)
  rintro ⟨u,v,c,d,n⟩
  exact n ((one c).trans (one d).symm)

theorem improved (limit) : ¬ Hard limit a := by
  rintro ⟨u,_,au,_,_,_,m,_⟩
  rcases two au with rfl|rfl
  · exact only graph.1 m
  exact only graph.2 m

theorem strict : ProtectBeta.Hard (fun _ _ => 0) a ∧ ¬ Hard (fun _ _ => 0) a :=
  ⟨old,improved _⟩

theorem inhabited :
    ∃ f, EffectiveStrategy f ∧ Legal f ∧ (∀ x, Acts f x) ∧ Catches f ∧
      ∀ x y, Converts x a → Converts y a → Intersect f x y := by
  obtain ⟨f,e,l,s,c,m⟩ := controlled (fun _ _ => 0) fun _ _ => C.const _ _
  refine ⟨f,e,l,s,c,fun x y p q => ?_⟩
  have hit {t} (h : Converts a t) := (m a t h).resolve_right (improved _)
  obtain ⟨i,j,r⟩ := hit (Enumeration.graph.reverse p)
  obtain ⟨k,n,t⟩ := hit (Enumeration.graph.reverse q)
  refine ⟨j+k,n+i,?_⟩
  rw [RedirectCore.iterate_add,RedirectCore.iterate_add,← r,← t,
    ← RedirectCore.iterate_add,← RedirectCore.iterate_add,Nat.add_comm i k]

theorem stationaryOnly : Step omega omega ∧ ¬ Fork omega ∧
    ∀ f, Acts f omega → f omega = omega := by
  have same (x) (h : Step omega x) : x = omega :=
    List.mem_singleton.mp (show x ∈ [omega] from (mem_steps_iff_step _ _).mpr h)
  refine ⟨Residual.selfStep.2,?_,fun f h => ?_⟩
  · rintro ⟨x,_,u,_⟩
    exact u.2 (same x u.1)
  exact (h.resolve_right fun u => u.2 (same _ u.1)).2

def erase := lam I ⬝ var 4
def twice := lam (var 0 ⬝ var 0) ⬝ var 4

theorem singleton (h : Machine) {x y} (r : steps x = [y]) (n : y ≠ x) : run h x = y := by
  have c : Changes x y := ⟨(mem_steps_iff_step _ _).mp (by rw [r]; simp),n⟩
  have m := (step h x).1.resolve_left (fun a => a.1 y c)
  have u := (mem_steps_iff_step _ _).mpr m.1
  rw [r] at u
  exact List.mem_singleton.mp u

theorem scopes (h : Machine) : run h erase = I ∧ need erase = 5 ∧ need (run h erase) = 0 ∧
    run h twice = var 4 ⬝ var 4 ∧ need twice = 5 ∧ need (run h twice) = 5 := by
  have e := singleton h (x := erase) (y := I) rfl (by decide)
  have d := singleton h (x := twice) (y := var 4 ⬝ var 4) rfl (by decide)
  rw [e,d]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem closedRules : ∃ h : Machine, EffectiveStrategy h.f ∧ EffectiveStrategy (run h) ∧
    run h erase = I ∧ run h twice = var 4 ⬝ var 4 := by
  obtain ⟨f,e,_,s,c,_⟩ := inhabited
  let h : Machine := ⟨f,fun t _ => s t,fun t _ => c t _ (ofPath (betaSystem.develops t))⟩
  exact ⟨h,e,runCode h e,(scopes h).1,(scopes h).2.2.2.1⟩

end FrontierResearch.Proper.Examples
