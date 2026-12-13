import FrontierResearch.SyncDelay

/-! Exact parallel distance after application. Project a path at a common late round so that the existing neighbor classification applies. -/
namespace FrontierResearch.Sync
open Beta Tm Strategy Cofinal Protect Block Ends
open Tail (G)
open Ray (stage)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j : Nat} {l : List Tm}

open Context (Span)
open Ray (Repeats chain)
open Clock (I)
open Phase (Short Adj)
open DirectedReturn

theorem eventual (p : Span n x y) (r : Repeats x) :
    ∃ k, ∀ j, k ≤ j → Short n (stage x j) (stage y j) := by
  induction p with
  | nil => exact ⟨0,fun _ _ => .nil _ _⟩
  | @cons x u y m e _ ih =>
    have h := transfer (down G (toPath (par_imp_multi e))) r
    obtain ⟨d,g⟩ := ih h
    obtain ⟨a,b⟩ := Phase.eventual r
    obtain ⟨c,f⟩ := Phase.eventual h
    refine ⟨a+c+d,fun j l => .cons ?_ (g _ (by omega))⟩
    exact ⟨b _ (by omega),f _ (by omega),Ray.tracks e j⟩

theorem indexBound (p : Short n x y) (e : x = point i) (f : y = point j) :
    j ≤ i+n := by
  induction p generalizing i with
  | nil =>
    have := Block.distinct (e.symm.trans f)
    omega
  | cons a _ ih =>
    subst_vars
    obtain ⟨k,b,_,h⟩ := Chain.neighbor a.2.1 a.2.2
    have := ih b rfl
    omega

theorem stationary (i j) : stage (point i) j = point i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change star (stage _ _) = _
    rw [ih,fixed]

theorem distance (p : Near n (point i) (point j)) : j ≤ i+n := by
  obtain ⟨u,v,e⟩ := p
  rw [stationary,stationary] at e
  obtain ⟨k,g⟩ := eventual e (Periodic.repeats ⟨0,fixed i⟩)
  exact indexBound (g k (Nat.le_refl _)) (stationary _ _) (stationary _ _)

theorem toStage (x : Tm) (n : Nat) : Near 0 x (stage x n) :=
  ⟨n,0,.nil _⟩

theorem upTo (n) : Near n (point 0) (point n) := by
  induction n with
  | zero => exact toStage _ 0
  | succ n ih => exact ih.trans (.edge (Chain.adjacent n))

/-- Arbitrary increase of the least distance after applying two
synchronized functions to the very same normal argument. -/
theorem applied (n) :
    stage (chain n ⬝ gate) (n+1) = stage gate (n+1) ∧
    Near (n+1) (gate ⬝ I) (chain n ⬝ gate ⬝ I) ∧
    ∀ m, Near m (gate ⬝ I) (chain n ⬝ gate ⬝ I) → n+1 ≤ m := by
  have l : Near 0 (gate ⬝ I) (point 0) := toStage _ 1
  have r := toStage (chain n ⬝ gate ⬝ I) (n+2)
  rw [caughtUp] at r
  refine ⟨(front n _).1,?_,?_⟩
  · simpa using (l.trans (upTo (n+1))).trans r.reverse
  · intro m h
    have b := distance ((l.reverse.trans h).trans r)
    omega

end FrontierResearch.Sync
