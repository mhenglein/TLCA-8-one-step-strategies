import FrontierResearch.LinearBase

/-! Three complete developments make one new layer, independently of the length r. -/
namespace FrontierResearch.Linear
open Beta Tm Cofinal Strategy Protect Block Ends
open Diagonal (size Closed ClosedAt)
open Context (High)
open Forced (Normal Sole E K layers)
open Delay (anyScope constSub)
open Separator (Way Large Common)
local infixl:70 " ⬝ " => Tm.app
variable {x y z a b : Tm} {r i k : Nat}

theorem substitute (σ) (f t r) :
    subst σ (nest f t r) = nest (subst σ f) (subst σ t) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [nest,subst,ih,nest]

theorem launch (r) : Sole (A r ⬝ H) (nest H core r) := by
  have s := Sole.root (normalA r) normalH
  rw [beta,substitute] at s
  exact s

theorem produce (r) : Sole (core ⬝ A r) (E 0 (base r)) := by
  have s := Sole.root normalCore (normalA r)
  change Sole (core ⬝ A r)
    (E 0 (shift 1 (A r) ⬝ H ⬝ shift 1 (A r))) at s
  rwa [Numerals.shift_closed (closedA _)] at s

theorem nestStar (r) : star (nest H core r) = L r := by
  induction r with
  | zero => exact normalCore.2
  | succ i ih =>
    change lam (shift 1 (star (nest H core i)) ⬝ var 0) = _
    rw [ih,Numerals.shift_closed (closedL _)]
    rfl

theorem isLam (i) : ∃ b, L i = lam b := by cases i <;> exact ⟨_,rfl⟩

theorem develop (i) : star (L i) = core := by
  induction i with
  | zero => exact normalCore.2
  | succ i ih =>
    obtain ⟨b,h⟩ := isLam i
    rw [h,star] at ih
    rw [L,wrap,h,star,star,star,lam.inj ih]
    rfl

theorem inner (r i) : star (L i ⬝ A r) = E 0 (base r) := by
  obtain ⟨b,h⟩ := isLam i
  have p := develop i
  rw [h,star] at p
  rw [h,star,lam.inj p]
  exact (produce r).dev

theorem second (r) (p : 0 < r) : star (nest H core r ⬝ A r) = L r ⬝ A r := by
  rw [star,nestStar,(normalA _).2]
  intro b
  cases r with
  | zero => omega
  | succ => simp [nest]

theorem three (r) (p : 0 < r) : Ray.stage (base r) 3 = E 0 (base r) := by
  change star (star (star (A r ⬝ H ⬝ A r))) = _
  rw [(launch r).follow,(normalA _).2,second r p,inner]

theorem cycle (r j) (p : 0 < r) : Period (stack r j) 2 := by
  have h : Closed (Ray.stage (layers 0 j (base r)) 1) := by
    rw [Forced.devLayers]
    apply Forced.closedLayers
    change Closed (star (A r ⬝ H ⬝ A r))
    rw [(launch r).follow,(normalA _).2]
    exact ⟨closedNest closedH closedCore _,closedA _⟩
  change Closed (star (layers 0 j (base r))) at h
  unfold Period stack
  rw [layers,Forced.first,Forced.devE _ h,Forced.devQ,← Forced.first,Forced.devLayers,
    three _ p,Forced.next,layers]

end FrontierResearch.Linear
