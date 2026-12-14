import FrontierResearch.SeparatorEntry
import FrontierResearch.ForcedGrowth

/-! Closed normal terms giving arbitrarily long strings of linear contractions. -/
namespace FrontierResearch.Linear
open Beta Tm Cofinal Strategy Protect Block Ends
open Diagonal (size Closed ClosedAt)
open Context (High)
open Forced (Normal Sole E K layers)
open Delay (anyScope constSub)
open Separator (Way Large Common)
local infixl:70 " ⬝ " => Tm.app
variable {x y z a b : Tm} {r i k : Nat}

def H := lam (lam (var 1 ⬝ var 0))
def F (h) := lam (E 0 (var 1 ⬝ h ⬝ var 1))
def core := F H

def nest (f x : Tm) : Nat → Tm
  | 0 => x
  | i+1 => f ⬝ nest f x i

def A (r) := lam (nest (var 0) (F (var 2)) r)
def base (r) := A r ⬝ H ⬝ A r
def wrap (x) := lam (x ⬝ var 0)
def L : Nat → Tm
  | 0 => core
  | i+1 => wrap (L i)

def U (r i) := L i ⬝ A r ⬝ K 0
def stack (r j) := layers 0 (j+1) (base r) ⬝ K 0
def floorSize (r : Nat) := 34 + 2*r
def cut (r) := [(U r 0,stack r 0)]

theorem closedH : Closed H := by simp [Closed,H,ClosedAt]
theorem closedCore : Closed core := by
  change ClosedAt 2 (Forced.V 0 1 ⬝ (var 1 ⬝ H ⬝ var 1))
  exact ⟨Forced.scopeV _ (by decide),⟨by simp [ClosedAt],anyScope closedH 2⟩,by simp [ClosedAt]⟩

theorem normalH : Normal H := ⟨rfl,rfl⟩
theorem normalCore : Normal core := ⟨rfl,rfl⟩

theorem closedNest (p : ClosedAt k x) (q : ClosedAt k y) (i) :
    ClosedAt k (nest x y i) := by
  induction i with
  | zero => exact q
  | succ _ ih => exact ⟨p,ih⟩

theorem closedA (r) : Closed (A r) :=
  closedNest (k := 1) (x := var 0) (by simp [ClosedAt])
    (y := F (var 2)) ⟨Forced.scopeV _ (by decide),⟨by simp [ClosedAt],by simp [ClosedAt]⟩,by simp [ClosedAt]⟩ r

theorem normalA (r) : Normal (A r) := by
  apply Normal.bind
  induction r with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    have h : Normal (var 0) := ⟨rfl,rfl⟩
    exact h.apply ih (by intros; simp)

theorem closedBase (r) : Closed (base r) := ⟨⟨closedA _,closedH⟩,closedA _⟩

theorem closedL (i) : Closed (L i) := by
  induction i with
  | zero => exact closedCore
  | succ i ih => exact ⟨anyScope ih 1,by simp [ClosedAt]⟩

theorem sizeA (r) : size (A r) = 12 + 2*r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    unfold A at *
    rw [size] at ih
    rw [size,nest,size,size]; omega

theorem sizeBase (r) : size (base r) = 31 + 4*r := by
  rw [base,size,size,sizeA,show size H = 5 from rfl]; omega

theorem sizeL (i) : size (L i) = 15 + 3*i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [L,wrap,size,size,ih,size]; omega

theorem sizeU (r i) : size (U r i) = floorSize r + 3*i := by
  rw [U,size,size,sizeL,sizeA,show size (K 0) = 5 by rfl,floorSize]; omega

theorem sizeE (x) : size (E 0 x) = size x + 5 := by
  rw [E,size,size,show size (Forced.V 0 1) = 3 by rfl]; omega

theorem sizeStack (r j) : size (stack r j) = 42 + 4*r + 5*j := by
  have h (n) : size (layers 0 n (base r)) = 31 + 4*r + 5*n := by
    induction n with
    | zero => exact sizeBase _
    | succ n ih => rw [layers,sizeE,ih]; omega
  rw [stack,size,h,show size (K 0) = 5 by rfl]; omega

end FrontierResearch.Linear
