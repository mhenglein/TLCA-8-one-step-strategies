import FrontierResearch.LinearStacks
import FrontierResearch.Residual

/-! Track the original inner redex through each linear substitution. -/
namespace FrontierResearch.Linear
open Beta Tm Cofinal Strategy Protect Block Ends
open Diagonal (size Closed ClosedAt)
open Context (High)
open Forced (Normal Sole E K layers)
open Delay (anyScope constSub)
open Separator (Way Large Common)
local infixl:70 " ⬝ " => Tm.app
variable {x y z : Tm} {r i k : Nat}

open Residual (Term erase plug sub)
open Residual.Term
open Separator (uses)
variable {s t : Term}

def plain : Tm → Term
  | var i => v i
  | lam x => l (plain x)
  | app x y => a false (plain x) (plain y)

theorem underlying (x) : erase (plain x) = x := by
  induction x <;> simp_all [erase,plain]

theorem sameSub (p : ClosedAt k (erase s)) (σ : Nat → Term)
    (h : ∀ j, j < k → σ j = v j) : sub σ s = s := by
  induction s generalizing k σ with
  | v j => exact h j p
  | a m f x ih jh => rw [sub,ih p.1 σ h,jh p.2 σ h]
  | l b ih =>
    rw [sub,ih (k := k+1) p]
    intro i hi
    cases i with
    | zero => rfl
    | succ i => rw [Residual.up,h i (by omega)]; rfl

theorem noUse (p : ClosedAt k x) : uses k x = 0 := by
  induction x generalizing k with
  | var i =>
    have d : i < k := p
    simp [uses,Nat.ne_of_lt d]
  | app f a ih jh => rw [uses,ih p.1,jh p.2]
  | lam b ih => exact ih p

def markedL : Nat → Term
  | 0 => plain core
  | i+1 => l (a (i == 0) (markedL i) (v 0))

def marked (r i : Nat) :=
  a false (a (i == 0) (markedL i) (plain (A r))) (plain (K 0))

theorem cleanL (i) : erase (markedL i) = L i := by
  induction i with
  | zero => exact underlying _
  | succ i ih => rw [markedL,erase,erase,ih]; rfl

theorem clean (r i) : erase (marked r i) = U r i := by
  rw [marked,erase,erase,cleanL,underlying,underlying]
  rfl

/-- Count marks independently of their placement. -/
def marks : Term → Nat
  | v _ => 0
  | l f => marks f
  | a m f x => (if m then 1 else 0) + marks f + marks x

def validMarks : Term → Prop
  | v _ => True
  | l f => validMarks f
  | a m f x => (m = true → erase f = core) ∧ validMarks f ∧ validMarks x

theorem unmarked (x) : marks (plain x) = 0 ∧ validMarks (plain x) := by
  induction x <;> simp_all [plain,marks,validMarks]

theorem singleL (i) : marks (markedL i) = (if i == 0 then 0 else 1) ∧
    validMarks (markedL i) := by
  induction i with
  | zero => exact unmarked core
  | succ i ih =>
    rw [markedL,marks,marks,ih.1]
    cases i <;> simp [marks,validMarks,ih.2,cleanL,L]

theorem single (r i) : marks (marked r i) = 1 ∧ validMarks (marked r i) := by
  rw [marked,marks,marks,(singleL i).1,(unmarked _).1,(unmarked _).1]
  cases i <;> simp [validMarks,(unmarked _).2,(singleL _).2,cleanL,L]

/-- The unmarked redex selected on the left uses the argument once. -/
def Once (s t : Term) :=
  ∃ f x y, s = a false (a false (l f) x) y ∧
    uses 0 (erase f) = 1 ∧ t = a false (plug f x) y

theorem Once.residual (p : Once s t) : Residual.Contract s t := by
  obtain ⟨_,_,_,rfl,_,rfl⟩ := p
  exact .left .root

theorem transfer (r i) : Once (marked r (i+1)) (marked r i) := by
  have h : Closed (erase (markedL i)) := by rw [cleanL]; exact closedL _
  refine ⟨a (i == 0) (markedL i) (v 0),plain (A r),plain (K 0),rfl,?_,?_⟩
  · rw [erase,uses,noUse h]; rfl
  · rw [plug,sub,sameSub h _ (by intro j g; omega)]
    rfl

/-- The remaining mark on the left is precisely the next contraction. -/
theorem fires (r) : ∃ f x y t,
    marked r 0 = a false (a true (l f) x) y ∧
    t = a false (plug f x) y ∧ Residual.Contract (marked r 0) t ∧
    erase t = stack r 0 := by
  have h : ∃ f x y, marked r 0 = a false (a true (l f) x) y := by
    exact ⟨_,_,_,rfl⟩
  obtain ⟨f,x,y,e⟩ := h
  have q : Residual.Contract (marked r 0) (a false (plug f x) y) := by
    rw [e]
    exact .left .root
  have s := Residual.underlying q
  rw [clean] at s
  exact ⟨f,x,y,_,e,rfl,q,(last r).only s⟩

end FrontierResearch.Linear
