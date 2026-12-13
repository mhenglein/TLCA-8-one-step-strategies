import FrontierResearch.EndSealPath

/-! A literal copy of a marker can also arise by reduction. Read
every such copy as one fresh variable, including under binders. -/
namespace FrontierResearch.Ends.Seal
open Beta Tm Strategy Cofinal Protect Block Diagonal
open Tail (G)
open Ray (stage develops)
open Root (Member)
variable {x y u v t a b r m : Tm} {k i j : Nat} {l : List Tm}

def read (m : Tm) (k : Nat) (x : Tm) : Tm :=
  if x = m then var k else
  match x with
  | var i => var i
  | lam t => lam (read m (k+1) t)
  | app t u => app (read m k t) (read m k u)

theorem restore (h : Inert m) (c : ClosedAt i x) :
    fill i m (read m i x) = x ∧ ∀ k, fill i (var k) (read m i x) = read m k x := by
  induction x generalizing i with
  | var j =>
    by_cases e : var j = m
    · simp [read,e,fill,subst,put]
    have q : j ≠ i := Nat.ne_of_lt c
    simp [read,e,fill,subst,put,q]
  | lam b ih =>
    have e : lam b ≠ m := Ne.symm (h.head b)
    obtain ⟨a,d⟩ := ih (i := i+1) c
    rw [read,if_neg e,binds h,a]
    refine ⟨rfl,fun k => ?_⟩
    rw [read,if_neg e,fill,subst,binder]
    exact congrArg lam (d (k+1))
  | app a b ih jh =>
    by_cases e : app a b = m
    · rw [read,if_pos e]
      refine ⟨?_,fun k => ?_⟩
      · rw [fill,subst,put,if_pos rfl,e]
      rw [read,if_pos e,fill,subst,put,if_pos rfl]
    obtain ⟨a',d⟩ := ih c.1
    obtain ⟨b',g⟩ := jh c.2
    rw [read,if_neg e]
    constructor
    · change app (fill i m _) (fill i m _) = _
      rw [a',b']
    intro k
    rw [read,if_neg e]
    change app (fill i (var k) _) (fill i (var k) _) = _
    rw [d,g]

theorem decode (h : Inert m) (x k) : read m k (fill k m x) = read m k x := by
  induction x generalizing k with
  | var j =>
    by_cases e : j = k
    · subst j
      simp [fill,subst,put,read]
      rw [read.eq_def,if_pos rfl]
    rw [fill,subst,put,if_neg e]
  | lam b ih =>
    rw [binds h,read,if_neg (Ne.symm (h.head _)),read,
      if_neg (Ne.symm (h.head _))]
    exact congrArg lam (ih _)
  | app a b ih jh =>
    by_cases e : fill k m (app a b) = m
    · have d := congrArg size e
      change size (app (fill k m a) (fill k m b)) = size m at d
      rw [size] at d
      change read m k (app (fill k m a) (fill k m b)) = _
      rw [short h (k := k) (x := a) (by omega),short h (k := k) (x := b) (by omega)]
    have n : app a b ≠ m := by
      intro d
      apply e
      rw [d]
      exact unchanged ((Proper.least _ k).mpr
        (Nat.le_trans ((Proper.least _ _).mp h.closed) (Nat.zero_le _))) _
    rw [read.eq_def,if_neg e,read,if_neg n]
    change app (read m k (fill k m a)) (read m k (fill k m b)) = _
    rw [ih,jh]

end FrontierResearch.Ends.Seal
