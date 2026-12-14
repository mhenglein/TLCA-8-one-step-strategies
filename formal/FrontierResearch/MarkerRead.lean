import FrontierResearch.MarkerDepth

/-! An argument that contains the marker can be read back, including under binders. -/
namespace FrontierResearch.Marker
open Beta Tm Cofinal Strategy Protect Block Ends Count Context Passage
open Diagonal (size ClosedAt Closed)
open Tail (G)
open Seal (fill put binder unchanged)
open Root (Member)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b f g t : Tm} {k i j n m o : Nat}

theorem Depth.scope (d : Depth k x i) : ClosedAt (k+1) x := by
  induction d with
  | mark => exact Nat.lt_succ_self _
  | lam _ ih => exact ih
  | left _ c ih => exact ⟨ih,(Proper.least _ _).mpr (Nat.le.step ((Proper.least _ _).mp c))⟩
  | right c _ ih => exact ⟨(Proper.least _ _).mpr (Nat.le.step ((Proper.least _ _).mp c)),ih⟩

theorem under (k a x) : fill k a (lam x) = lam (fill (k+1) (shift 1 a) x) := by
  rw [fill,subst,binder]

theorem clear (d : Depth k a i) (b : ClosedAt (k+1) x)
    (e : ClosedAt k (fill k a x) ∨ size (fill k a x) < size a) : ClosedAt k x := by
  induction x generalizing k a with
  | var j =>
    by_cases h : j = k
    · simp only [fill,subst,put,if_pos h] at e
      exact (e.elim d.fresh (Nat.lt_irrefl _)).elim
    change j < k+1 at b
    exact show j < k by omega
  | lam x ih =>
    rw [under] at e
    apply ih d.shift b
    exact e.imp_right (by rw [size,shift_eq,sizeRen]; omega)
  | app f z ih jh =>
    change ClosedAt k (fill k a f ⬝ fill k a z) ∨ size (fill k a f ⬝ fill k a z) < _ at e
    rw [size] at e
    exact ⟨ih d b.1 (e.imp (fun h => h.1) (by omega)),jh d b.2 (e.imp (fun h => h.2) (by omega))⟩

theorem atom (d : Depth k a i) (b : ClosedAt (k+1) x) (e : fill k a x = a) : x = var k := by
  have n : ¬ClosedAt k x := fun h => d.fresh (by rwa [← e,unchanged h])
  cases x with
  | var j => simp only [ClosedAt] at b n; rw [show j = k by omega]
  | lam x =>
    rw [under] at e
    have h := congrArg size e
    rw [size,shift_eq] at h
    exact (n (clear (x := x) d.shift b (.inr (by rw [shift_eq,sizeRen];omega)))).elim
  | app f z =>
    change fill k a f ⬝ fill k a z = a at e
    have h := congrArg size e
    rw [size] at h
    exact (n ⟨clear d b.1 (.inr (by omega)),clear d b.2 (.inr (by omega))⟩).elim

theorem readVar (d : Depth k a i) (b : ClosedAt (k+1) (var n)) (c : ClosedAt (k+1) y)
    (e : fill k a (var n) = fill k a y) : var n = y := by
  by_cases h : n = k
  · subst n
    rw [fill,subst,put,if_pos rfl] at e
    exact (atom d c e.symm).symm
  have g : ClosedAt k (var n) := by simp only [ClosedAt] at b ⊢; omega
  rw [unchanged g] at e
  rwa [unchanged (clear d c (.inl (e ▸ g)))] at e

theorem read (d : Depth k a i) (b : ClosedAt (k+1) x) (c : ClosedAt (k+1) y)
    (e : fill k a x = fill k a y) : x = y := by
  induction x generalizing k y a with
  | var => exact readVar d b c e
  | lam x ih =>
    cases y with
    | var => exact (readVar d c b e.symm).symm
    | app => cases e
    | lam y =>
      rw [under,under] at e
      exact congrArg lam (ih d.shift b c (Tm.lam.inj e))
  | app x z ih jh =>
    cases y with
    | var => exact (readVar d c b e.symm).symm
    | lam => cases e
    | app f v =>
      have h := Tm.app.inj e
      rw [ih d b.1 c.1 h.1,jh d b.2 c.2 h.2]

end FrontierResearch.Marker
