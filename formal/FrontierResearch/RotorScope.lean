import FrontierResearch.RotorTest

/-! Only the fresh variable at index zero can be free in the
packed term. Its last argument exhibits an occurrence. -/
namespace FrontierResearch.Rotor
open Beta Tm Strategy Proper Diagonal Ray Block
variable {a f x : Tm} {k p : Nat}

theorem rename {r : Nat → Nat} {j : Nat} (h : ClosedAt k x)
    (g : ∀ i, i < k → r i < j) : ClosedAt j (ren r x) := by
  induction x generalizing k j r with
  | var i => exact g i h
  | app _ _ ih jh => exact ⟨ih h.1 g,jh h.2 g⟩
  | lam b ih =>
    apply ih (k := k+1) (j := j+1) (r := under r) h
    intro i l
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ _ => exact Nat.succ_lt_succ (g _ (Nat.lt_of_succ_lt_succ l))

theorem liftScope (h : ClosedAt k x) : ClosedAt (k+1) (lift x) :=
  rename h fun _ s => Nat.succ_lt_succ s

theorem pushScope (n) (m : ClosedAt k f) (h : ClosedAt k a) : ClosedAt k (push n f a) := by
  induction n generalizing k f a with
  | zero => exact ⟨m,h⟩
  | succ _ ih =>
    exact ih (k := k+1) (f := app (lift f) (var 0)) ⟨liftScope m,Nat.zero_lt_succ _⟩ (liftScope h)

theorem turnScope (n) (m : ClosedAt k f) : ClosedAt k (turn n f) :=
  pushScope (k := k+1) (f := app (lift f) (lift f)) (a := var 0) n
    ⟨liftScope m,liftScope m⟩ (Nat.zero_lt_succ _)

theorem baseScope (n : Nat) : Closed (base n) :=
  turnScope (k := 0) (f := seed n) n (turnScope (k := 1) (f := var 0) n (Nat.zero_lt_succ _))

theorem stageScope (h : Closed x) (i : Nat) : Closed (stage x i) := by
  apply (least _ _).mpr
  exact Nat.le_trans (cheaper (ofPath (develops x i))) ((least _ _).mp h)

theorem packed (p) (h : Closed x) : ClosedAt 1 (pack x p) := by
  suffices ∀ j n, ClosedAt 1 (build (base p) n (phases x j)) from this (p+1) 0
  intro j n
  induction j generalizing n with
  | zero => exact Diagonal.weaken (baseScope _)
  | succ j ih =>
    exact pushScope (a := mark (stage x j)) n (ih (n+1))
      ⟨Nat.zero_lt_succ _,Diagonal.weaken (stageScope h j)⟩

theorem exposed (x p) : ¬ Closed (pack x p) :=
  fun h => Nat.lt_irrefl 0 h.2.1

theorem valid (n : Nat) (h : need x ≤ n) (e : Period x p) : Static (wrapAll x n p) :=
  ⟨packed p (scope h),congrArg lam (fixed (closePeriod n e))⟩

end FrontierResearch.Rotor
