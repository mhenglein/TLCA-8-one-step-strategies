import FrontierResearch.ContextInside

/-! Uniform contradiction thresholds over the two bounded siblings. No decision procedure for reduction is assumed. -/
namespace FrontierResearch.Context
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open LiftHead (Walk)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j : Nat} {l : List Tm}

variable {F J : Tm → Tm}

variable {h r : Nat} {P : Nat → Tm → Prop} {s : Tm}

def FreeFrom (l : List Tm) (P : Nat → Tm → Prop) (k : Nat) (F J : Tm → Tm) (n : Nat) :=
  ∀ s u v, ¬ Trouble l P k F J n s u v

theorem free (e : ¬ Bad l P k F J) : ∃ n, FreeFrom l P k F J n := by
  apply Classical.byContradiction
  intro a
  apply e
  intro n
  apply Classical.byContradiction
  exact fun b => a ⟨n,fun s u v t => b ⟨s,u,v,t⟩⟩

theorem FreeFrom.grow (e : FreeFrom l P k F J n) (p : n ≤ m) :
    FreeFrom l P k F J m := fun _ _ _ t => e _ _ _ (t.less p)

theorem overList {α} (a : List α) (P : α → Nat → Prop)
    (grow : ∀ x i j, i ≤ j → P x i → P x j)
    (each : ∀ x, ∃ n, P x n) : ∃ n, ∀ x ∈ a, P x n := by
  induction a with
  | nil => exact ⟨0,by simp⟩
  | cons x l ih =>
    obtain ⟨i,f⟩ := each x
    obtain ⟨j,g⟩ := ih
    refine ⟨i+j,fun y p => ?_⟩
    rcases List.mem_cons.mp p with rfl|a
    · exact grow _ i _ (by omega) f
    exact grow _ j _ (by omega) (g _ a)

/-- When the sibling is bounded at both ends there are only
finitely many smaller problems at the next depth. -/
theorem uniform (A B : Tm → Tm → Tm) (b : Nat)
    (e : ∀ x y, ClosedAt k x → G.Red x y → ¬ Bad l P k (A x) (B y)) :
    ∃ n, ∀ x y, ClosedAt k x → G.Red x y → size x ≤ b → size y ≤ b →
      FreeFrom l P k (A x) (B y) n := by
  let P := fun x y n => ClosedAt k x → G.Red x y → FreeFrom l P k (A x) (B y) n
  obtain ⟨n,f⟩ := overList (terms k b)
    (fun x n => ∀ y ∈ terms k b, P x y n)
    (fun _ _ _ a u y m c r => (u y m c r).grow a) fun x =>
      overList (terms k b) (P x) (fun _ _ _ a u c r => (u c r).grow a) fun y => by
        by_cases q : ClosedAt k x ∧ G.Red x y
        · obtain ⟨m,z⟩ := free (e x y q.1 q.2)
          exact ⟨_,fun _ _ => z⟩
        exact ⟨0,fun a r => False.elim (q ⟨a,r⟩)⟩
  exact ⟨n,fun x y c r i j => f x (bounded c i) y (bounded (Seal.within c r) j) c r⟩

end FrontierResearch.Context
