import FrontierResearch.LinearDevelop

/-! Every redex position has the same contractum along the last r steps. -/
namespace FrontierResearch.Linear
open Beta Tm Cofinal Strategy Protect Block Ends
open Diagonal (size Closed ClosedAt)
open Context (High)
open Forced (Normal Sole E K layers)
open Delay (anyScope constSub)
open Separator (Way Large Common)
local infixl:70 " ⬝ " => Tm.app
variable {x y z a b : Tm} {r i k : Nat}

theorem unwind (c : Closed x) (z) : Step (wrap x ⬝ z) (x ⬝ z) := by
  have p := Step.root (x ⬝ var 0) z
  rw [beta,subst,constSub c] at p
  exact p

theorem collapse (p : Closed (lam b)) : beta b (var 0) = b :=
  Diagonal.substClosed (k := 1) p _ (by
    intro i h
    obtain rfl : i = 0 := by omega
    rfl)

theorem shorter (i) (p : Step (L (i+1)) y) : y = L i := by
  induction i generalizing y with
  | zero =>
    cases p with
    | lam e =>
      cases e with
      | root => rfl
      | appLeft j => exact (normalCore.no j).elim
      | appRight j => cases j
  | succ i ih =>
    rw [L,wrap] at p
    cases p with
    | lam e =>
      cases e with
      | root => exact congrArg lam (collapse (closedL (i+1)))
      | appLeft j => rw [ih j]; rfl
      | appRight j => cases j

theorem forced (r i) (p : Step (U r (i+1)) y) : y = U r i := by
  cases p with
  | appRight e => exact ((Forced.normalK _).no e).elim
  | appLeft e =>
    cases e with
    | root =>
      change beta (L i ⬝ var 0) (A r) ⬝ K 0 = _
      rw [beta,subst,constSub (closedL i)]
      rfl
    | appLeft j => rw [shorter i j]; rfl
    | appRight j => exact ((normalA _).no j).elim

theorem last (r) : Sole (U r 0) (stack r 0) := (produce r).left (Forced.normalK _)

theorem blocked (r i) : ¬ Way (floorSize r) (cut r) (U r i) (stack r 0) := by
  intro h
  induction i with
  | zero =>
    generalize h₁ : U r 0 = x at h
    cases h with
    | nil => cases h₁
    | cons e _ =>
      subst x
      have j := (last r).only (Ray.single e.1)
      exact e.2.2 (List.mem_singleton.mpr (congrArg (Prod.mk (U r 0)) j))
  | succ i ih =>
    generalize h₁ : U r (i+1) = x at h
    cases h with
    | nil => cases h₁
    | cons e t =>
      subst x
      cases forced _ _ (Ray.single e.1)
      exact ih t

theorem crossing (r) : Separator.Rise (floorSize r) (U r 0) (stack r 0) :=
  ⟨⟨⟨closedL _,closedA _⟩,Forced.closedK _⟩,by rw [sizeU]; omega,(last r).head.step,
    by rw [sizeStack,floorSize]; omega⟩

theorem valid (r) : Separator.Cut (floorSize r) (cut r) := by
  intro pair h
  obtain rfl := List.mem_singleton.mp h
  exact crossing r

theorem forward (r i) : Step (U r (i+1)) (U r i) :=
  .appLeft (unwind (closedL _) (A r))

theorem route (r i) : Way (floorSize r) (cut r) (U r i) (U r 0) := by
  apply Separator.strictPath (valid r)
  induction i with
  | zero => exact .nil _
  | succ i ih => exact .cons ⟨Ray.edge (forward r i),by rw [sizeU]; omega⟩ ih

end FrontierResearch.Linear
