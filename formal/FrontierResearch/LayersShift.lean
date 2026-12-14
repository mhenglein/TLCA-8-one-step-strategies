import FrontierResearch.LayersPair

/-! Synchronous projection of both readings at once. The grid proof
requires periodicity on one finite axis segment. The remaining cells
may be nonperiodic. -/
namespace FrontierResearch.Layers
open Beta FrontierResearch.Layers.LT Block
open Ray (stage)
variable {w : Timed} {n : Nat}

def reset (q : Mark) : Mark := ⟨q.l,q.r,0⟩
def plus (q : Mark) : Mark := ⟨q.l+1,q.r+1,0⟩
def advancePair (w : Timed) :=
  dev Mark.mix Mark.next (fun _ => true) (fn plus w)

theorem fresh_reset (w : Timed) : fresh (fn reset w) := by
  induction w with
  | var => rfl
  | lam _ _ ih => exact ⟨rfl,ih⟩
  | app _ _ _ ih jh => exact ⟨rfl,ih,jh⟩

theorem take_reset (c : Bool) (w : Timed) :
    takeBudget c (fn reset w) = takeBudget c w := by
  unfold takeBudget
  rw [fn_fn]
  cases c <;> rfl

theorem split_reset (p : split w) : split (fn reset w) := by
  rw [split_iff,shared,fn_fn]
  exact (split_iff w).mp p

theorem all_inc (t : Credit) :
    dev min Nat.pred (fun _ => true) (inc t) = advance t := by
  induction t with
  | var => rfl
  | lam _ _ ih => exact congrArg (LT.lam _) ih
  | app d f a ih jh =>
    cases f with
    | var | app =>
      have e := congr (congrArg (LT.app (d+1)) ih) jh
      exact e
    | lam q b =>
      have e := congr (congrArg (contract min Nat.pred (d+1) (q+1)) (LT.lam.inj ih).2) jh
      exact e

theorem read_pair {g : Mark → Nat} (h : Hom Mark.mix min g)
    (e : ∀ q, g q.next = Nat.pred (g q)) (j : ∀ q, g (plus q) = (g q).succ)
    (w : Timed) : fn g (advancePair w) = advance (fn g w) := by
  rw [advancePair,fn_dev (check := fun _ => true) h (fun _ => rfl) (fun q _ => e q)]
  have t : fn g (fn plus w) = inc (fn g w) := by
    simp only [inc,fn_fn,j]
  rw [t,all_inc]

theorem take_pair (c : Bool) (w : Timed) :
    takeBudget c (advancePair w) = advance (takeBudget c w) :=
  read_pair (hom_budget c) (next_budget c) (by intro q; cases c <;> rfl) w

theorem split_pair (p : split w) : split (advancePair w) := by
  rw [split_iff] at *
  change depth 0 (fn least (advancePair w))
  rw [read_pair hom_least next_least (by intro q; simp only [least,plus]; omega)]
  exact advance_depth p

def shifted (w : Timed) (n : Nat) := (rep advancePair w n).fn reset

theorem split_shifted (p : split w) (n : Nat) : split (shifted w n) := by
  apply split_reset
  induction n with
  | zero => exact p
  | succ _ ih => exact split_pair ih

def point (c : Bool) (w : Timed) (i : Nat) := (rep greedy (takeBudget c w) i).erase

theorem point_round (c : Bool) (w : Timed) (i : Nat) :
    (rep (round c) w i).erase = point c w i := by
  rw [← read_erase c, take_rounds]; rfl

theorem point_project (c : Bool) (w : Timed) (n i : Nat) :
    point c (shifted w n) i = stage (point c w i) n := by
  rw [point,shifted,take_reset,rep_map advancePair advance (takeBudget c) (take_pair c),
    project_many]; rfl

theorem point_step (c : Bool) (w : Timed) (i : Nat) :
    Par (point c w i) (point c w (i+1)) := greedy_erase _

end FrontierResearch.Layers
