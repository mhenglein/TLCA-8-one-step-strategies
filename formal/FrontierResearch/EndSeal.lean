import FrontierResearch.EndRoot
import FrontierResearch.ProperScope
import FrontierResearch.Numerals

/-! A free variable can be replaced by a sufficiently large closed term
that cannot expose a redex in the surrounding context. -/
namespace FrontierResearch.Ends.Seal
open Beta Tm Strategy Cofinal Protect Block Diagonal
open Tail (G)
open Ray (stage develops)
open Root (Member)
variable {x y u v t a b r m : Tm} {k i j : Nat} {l : List Tm}

structure Inert (m : Tm) : Prop where
  closed : Closed m
  head : ∀ b, m ≠ lam b
  fixed : star m = m
  still : ∀ t, Step m t → t = m

theorem marker (n : Nat) : ∃ m, Inert m ∧ n < size m := by
  have o : Inert Controls.omega := by
    refine ⟨⟨⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩,
      ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩⟩,(fun _ h => by cases h),rfl,fun t e => ?_⟩
    exact List.mem_singleton.mp (show t ∈ [Controls.omega] from (mem_steps_iff_step _ _).mpr e)
  induction n with
  | zero => exact ⟨_,o,by decide⟩
  | succ n ih =>
    obtain ⟨m,h,b⟩ := ih
    refine ⟨app Controls.omega m,⟨⟨o.closed,h.closed⟩,(fun _ e => by cases e),?_,?_⟩,?_⟩
    · exact congrArg (app Controls.omega) h.fixed
    · intro t e
      cases e with
      | appLeft e => rw [o.still _ e]
      | appRight e => rw [h.still _ e]
    · rw [size]; omega

def put (k : Nat) (r : Tm) (i : Nat) := if i = k then r else var i
abbrev fill (k : Nat) (r : Tm) := subst (put k r)

theorem binder (k r) : up (put k r) = put (k+1) (shift 1 r) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    by_cases h : i = k
    · subst i; simp [up,put]
    simp [up,put,h]; rfl

theorem unchanged (c : ClosedAt k x) (r) : fill k r x = x :=
  substClosed c _ fun _ h => if_neg (Nat.ne_of_lt h)

theorem binds (h : Inert m) (k x) : fill k m (lam x) = lam (fill (k+1) m x) := by
  rw [fill,subst,binder,Numerals.shift_closed h.closed]

theorem smaller (h : Inert m) (c : ClosedAt (k+1) x) : ClosedAt k (fill k m x) := by
  induction x generalizing k with
  | var i =>
    change i < k+1 at c
    by_cases e : i = k
    · rw [fill,subst,put,if_pos e]
      exact (Proper.least _ _).mpr (Nat.le_trans ((Proper.least _ _).mp h.closed) (Nat.zero_le _))
    rw [fill,subst,put,if_neg e]
    exact show i < k by omega
  | lam b ih => rw [binds h]; exact ih c
  | app f a ih jh => exact ⟨ih c.1,jh c.2⟩

theorem short (h : Inert m) (b : size (fill k m x) < size m) : fill k m x = x := by
  induction x generalizing k with
  | var i =>
    by_cases e : i = k
    · rw [fill,subst,put,if_pos e] at b; omega
    exact if_neg e
  | lam x ih =>
    rw [binds h,size] at b
    rw [binds h,ih (by omega)]
  | app f a ih jh =>
    change size (app (fill k m f) (fill k m a)) < _ at b
    rw [size] at b
    change app (fill k m f) (fill k m a) = _
    rw [ih (by omega),jh (by omega)]

theorem send (σ : Nat → Tm) (e : Step x y) : Step (subst σ x) (subst σ y) := by
  induction e generalizing σ with
  | root => rw [subBeta]; exact .root _ _
  | lam _ ih => exact .lam (ih _)
  | appLeft _ ih => exact .appLeft (ih σ)
  | appRight _ ih => exact .appRight (ih σ)

theorem forward (k m) (e : G.Red x y) : G.Red (fill k m x) (fill k m y) := by
  induction e with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (Ray.edge (send _ (Ray.single e))) ih

end FrontierResearch.Ends.Seal
