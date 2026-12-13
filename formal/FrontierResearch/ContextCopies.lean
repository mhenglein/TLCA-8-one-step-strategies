import FrontierResearch.ContextOne

/-! If a contraction copies an argument, change the copies one at a time so that some large copy is always present. -/
namespace FrontierResearch.Context
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open LiftHead (Walk)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j : Nat} {l : List Tm}

variable {F J : Tm → Tm}

structure Bypass (F : Tm → Tm) : Prop where
  ge : ∀ u, size u ≤ size (F u)
  path : ∀ {n u v}, n ≤ size u → n ≤ size v → G.Red u v → High n (F u) (F v)

inductive Result (k : Nat) (x : Tm) : (Tm → Tm) → Prop where
  | none : ClosedAt k x → Result k x (fun _ => x)
  | one {F : Tm → Tm} : One k x F → Result k x F
  | more {F : Tm → Tm} : Bypass F → Result k x F

theorem Result.mono (h : Result k x F) (p : G.Red u v) : G.Red (F u) (F v) := by
  cases h with
  | none => exact .nil _
  | one a =>
    induction p with
    | nil => exact .nil _
    | cons e _ ih => exact .cons (Ray.edge (a.step (Ray.single e))) ih
  | more b => exact (b.path (Nat.zero_le _) (Nat.zero_le _) p).map fun _ _ e => e.1

theorem High.left (p : High n x y) (a) : High n (x ⬝ a) (y ⬝ a) :=
  p.mapSize (· ⬝ a) Step.appLeft fun _ => by rw [size]; omega

theorem High.right (p : High n x y) (f) : High n (f ⬝ x) (f ⬝ y) :=
  p.mapSize (f ⬝ ·) Step.appRight fun _ => by rw [size]; omega

theorem byLeft (p : G.Red a b) (d : n ≤ size f) : High n (f ⬝ a) (f ⬝ b) := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons ⟨Ray.edge (.appRight (Ray.single e)),by rw [size]; omega⟩ ih

theorem byRight (p : G.Red f g) (d : n ≤ size a) : High n (f ⬝ a) (g ⬝ a) := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons ⟨Ray.edge (.appLeft (Ray.single e)),by rw [size]; omega⟩ ih

theorem Result.lam (h : Result (k+1) x F) : Result k (lam x) (fun u => lam (F u)) := by
  cases h with
  | none c => exact .none c
  | one g => exact .one (.lam g)
  | more b => exact .more ⟨fun u => Nat.le.step (b.ge u),fun i j e =>
      (b.path i j e).mapSize _ Step.lam fun _ => Nat.le_succ _⟩

theorem Result.app (h : Result k x F) (q : Result k y J) :
    Result k (x ⬝ y) (fun u => F u ⬝ J u) := by
  have w := @h.mono
  have z := @q.mono
  cases h with
  | more b =>
    cases q with
    | none => exact .more ⟨fun u => by rw [size]; have := b.ge u; omega,fun i j e => (b.path i j e).left _⟩
    | one c => exact .more ⟨fun u => by rw [size]; have := b.ge u; omega,fun i j e =>
        ((b.path i j e).left _).trans (byLeft (z _ _ e) (Nat.le_trans j (b.ge _)))⟩
    | more a => exact .more ⟨fun u => by rw [size]; have := b.ge u; omega,fun i j e =>
        ((b.path i j e).left _).trans ((a.path i j e).right _)⟩
  | none c =>
    cases q with
    | none d => exact .none ⟨c,d⟩
    | one d => exact .one (.right c d)
    | more b => exact .more ⟨fun u => by rw [size]; have := b.ge u; omega,fun i j e => (b.path i j e).right _⟩
  | one c =>
    cases q with
    | none d => exact .one (.left c d)
    | one d => exact .more ⟨fun u => by rw [size]; have := c.ge u; omega,fun i j e =>
        (byLeft (z _ _ e) (Nat.le_trans i (c.ge _))).trans (byRight (w _ _ e) (Nat.le_trans j (d.ge _)))⟩
    | more b => exact .more ⟨fun u => by rw [size]; have := c.ge u; omega,fun i j e =>
        ((b.path i j e).right _).trans (byRight (w _ _ e) (Nat.le_trans j (b.ge _)))⟩

end FrontierResearch.Context
