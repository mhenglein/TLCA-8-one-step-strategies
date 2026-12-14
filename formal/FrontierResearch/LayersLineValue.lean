import FrontierResearch.LayersLineStack

/-! One integer is unchanged by full development. Each parallel
step, including one through a nonperiodic term, changes it by at most one. -/
namespace FrontierResearch.LayersLine
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Diagonal (size ClosedAt Closed)
open Tail (G)
open Ray (stage develops)
open Phase (Around Adj)
open Delay (E closedE swap)
open Root (Member)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v t s : Tm} {i j n k l : Nat} {b c : Bool} {a q r : Int}

def value (b : Bool) (i j : Nat) : Int :=
  if b then (i : Int) - j else (j : Int) - i + 3

def At (q : Int) (t : Tm) := ∃ b i j, t = pair b i j ∧ value b i j = q

theorem At.unique (p : At q t) (h : At r t) : q = r := by
  obtain ⟨b,i,j,rfl,rfl⟩ := p
  obtain ⟨c,k,l,e,rfl⟩ := h
  obtain ⟨rfl,rfl,rfl⟩ := pairUnique e
  rfl

theorem At.next (p : At q t) : At q (star t) := by
  obtain ⟨b,i,j,rfl,rfl⟩ := p
  by_cases h : i < 3
  · exact ⟨_,_,_,wait h _ _,by cases b <;> simp [value] <;> omega⟩
  obtain ⟨n,rfl⟩ : ∃ n, i = n+3 := ⟨i-3,by omega⟩
  exact ⟨_,_,_,tick _ _ _,by cases b <;> simp [value] <;> omega⟩

theorem At.phase (p : At q x) (e : Around x y) : At q y := by
  obtain ⟨n,rfl⟩ := e
  induction n with
  | zero => exact p
  | succ _ ih => exact ih.next

theorem rootPar (h : Par (pair b (i+3) j) t) :
    (∃ k l, t = pair b k l ∧ i+3 ≤ k ∧ k ≤ i+4 ∧ j ≤ l ∧ l ≤ j+1) ∨
    (∃ k l, t = pair (!b) l k ∧ i ≤ k ∧ k ≤ i+1 ∧ j ≤ l ∧ l ≤ j+1) := by
  cases h with
  | app f a =>
    obtain ⟨k,rfl,p,q⟩ := par f
    obtain ⟨l,rfl,r,s⟩ := par a
    exact .inl ⟨_,_,rfl,p,q,r,s⟩
  | beta f a =>
    cases f with
    | app u v =>
      cases u
      obtain ⟨k,rfl,p,q⟩ := par v
      obtain ⟨l,rfl,r,s⟩ := par a
      refine .inr ⟨k,l,?_,p,q,r,s⟩
      unfold pair
      rw [Bool.not_not]
      change stack (!b) l ⬝ subst (betaSub (stack (!b) l)) (stack b k) = _
      rw [Delay.constSub (closed b k)]

theorem early (h : i < 3) (e : Par (pair b i j) t) :
    ∃ k l, t = pair b k l ∧ i ≤ k ∧ k ≤ i+1 ∧ j ≤ l ∧ l ≤ j+1 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
    cases e with
    | app f a =>
      obtain ⟨k,rfl,p,q⟩ := par f
      obtain ⟨l,rfl,r,s⟩ := par a
      exact ⟨_,_,rfl,p,q,r,s⟩

theorem At.jump (p : At q x) (h : Par x y) :
    ∃ r, At r y ∧ q - 1 ≤ r ∧ r ≤ q + 1 := by
  obtain ⟨b,i,j,rfl,rfl⟩ := p
  by_cases e : i < 3
  · obtain ⟨k,l,rfl,h₁,h₂,h₃,h₄⟩ := early e h
    exact ⟨_,⟨_,_,_,rfl,rfl⟩,by cases b <;> simp [value] <;> omega⟩
  obtain ⟨n,rfl⟩ : ∃ n, i = n+3 := ⟨i-3,by omega⟩
  rcases rootPar h with ⟨k,l,rfl,h₁,h₂,h₃,h₄⟩|⟨k,l,rfl,h₁,h₂,h₃,h₄⟩ <;>
    exact ⟨_,⟨_,_,_,rfl,rfl⟩,by cases b <;> simp [value] <;> omega⟩

theorem At.reached (p : At q x) (h : G.Red x y) : ∃ r, At r y := by
  induction h generalizing q with
  | nil => exact ⟨_,p⟩
  | cons e _ ih =>
    obtain ⟨_,u,_⟩ := p.jump (step_imp_par (Ray.single e))
    exact ih u

end FrontierResearch.LayersLine
