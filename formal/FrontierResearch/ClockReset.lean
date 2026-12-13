import FrontierResearch.ClockReturn

/-! A bounded check for entry into the counter. The test may also
accept ancestors. Whenever it succeeds the next reset stays accepted. -/
namespace FrontierResearch.Clock
open Beta Tm Cofinal Strategy Eff
local infixl:70 " ⬝ " => Tm.app

def root : Tm → Tm
  | app (lam b) x => beta b x
  | t => t

def reset (t : Tm) :=
  if apps (root t) + 1 = apps t then root t else t

def accepts (t : Tm) :=
  decide (System.iterate reset t (apps t) = G)

variable {t u : Tm}

theorem rootStep (t) : root t = t ∨ Step t (root t) := by
  cases t with
  | var => exact .inl rfl
  | lam => exact .inl rfl
  | app f a =>
    cases f with
    | var => exact .inl rfl
    | lam => exact .inr (.root _ _)
    | app => exact .inl rfl

theorem shorter (h : Form I t) (n : t ≠ G) : apps (root t)+1 = apps t := by
  cases h with
  | base => exact (n rfl).elim
  | @layer _ w e =>
    have z := (insert (a := I) e rfl).2
    change apps (I ⬝ beta w I) + 1 = apps (lam (var 0 ⬝ w) ⬝ I)
    simp only [apps,z]
    change 0 + apps w + 1 + 1 = 0 + apps w + 1 + 0 + 1
    omega
  | more => simp [root,I,apps,beta,subst,betaSub]

theorem resetStep (n : reset t ≠ t) : Step t (reset t) ∧ apps (reset t)+1 = apps t := by
  unfold reset at *
  split at n
  · rw [if_pos (by assumption)]
    exact ⟨(rootStep _).resolve_left n,by assumption⟩
  exact (n rfl).elim

theorem goesBack (t : Tm) (i : Nat) : Multi t (System.iterate reset t i) := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    rw [System.iterate]
    by_cases e : reset (System.iterate reset t i) = System.iterate reset t i
    · rw [e]; exact ih
    exact .tail ih (resetStep e).1

theorem returned (h : accepts t) : Multi t G := by
  have e := of_decide_eq_true h
  exact e ▸ goesBack t (apps t)

theorem unfoldReset (k : apps (reset t)+1 = apps t) :
    accepts t = accepts (reset t) := by
  have e : System.iterate reset t (apps t) = System.iterate reset (reset t) (apps (reset t)) := by
    rw [← k,Nat.add_comm,RedirectCore.iterate_add]
    rfl
  simp only [accepts,e]

theorem certified (h : accepts t) (n : t ≠ G) :
    Step t (reset t) ∧ apps (reset t)+1 = apps t ∧ accepts (reset t) := by
  have d : reset t ≠ t := by
    intro eq
    have same (i) : System.iterate reset t i = t := by
      induction i with
      | zero => rfl
      | succ _ ih => rw [System.iterate,ih,eq]
    exact n ((same _).symm.trans (of_decide_eq_true h))
  have p := resetStep d
  exact ⟨p.1,p.2,(unfoldReset p.2).symm.trans h⟩

theorem acceptsAll {t : Tm} (m : Multi G t) : accepts t := by
  by_cases n : t = G
  · subst t; rfl
  have k := shorter (form m) n
  have p : reset t = root t := if_pos k
  have e : reset t ≠ t := by rw [p]; intro z; rw [z] at k; omega
  have q := resetStep e
  rw [unfoldReset q.2]
  exact acceptsAll (.tail m q.1)
termination_by apps t
decreasing_by have := q.2; omega

end FrontierResearch.Clock
