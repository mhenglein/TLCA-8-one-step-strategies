import FrontierResearch.TrapExample
import FrontierResearch.SphereCheck

/-! Each generator produces one layer in three rounds. The rightmost
argument distinguishes the two generators after peeling the layers. -/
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

open Clock (I)

def body (b : Bool) :=
  E (if b then var 1 ⬝ var 1 ⬝ var 1 ⬝ var 1 else var 1 ⬝ I ⬝ I ⬝ var 1)
def gen (b : Bool) := lam (lam (lam (body b)))
def arg (b : Bool) := if b then gen b else I

def stack (b : Bool) : Nat → Tm
  | 0 => gen b ⬝ arg b ⬝ arg b ⬝ gen b
  | 1 => lam (lam (body b)) ⬝ arg b ⬝ gen b
  | 2 => lam (body b) ⬝ gen b
  | n+3 => E (stack b n)

def pair (b : Bool) (i j : Nat) := stack b i ⬝ stack (!b) j

theorem closed (b i) : Closed (stack b i) := by
  induction i using stack.induct with
  | case4 n ih => exact closedE ih
  | _ => cases b <;> simp [Closed,ClosedAt,stack,arg,gen,body,E,I]

theorem step (b i) : Step (stack b i) (stack b (i+1)) := by
  induction i using stack.induct with
  | case4 n ih => exact .lam (.appRight ih)
  | _ => cases b <;> apply (mem_steps_iff_step _ _).mp <;> decide

theorem develop (b i) : star (stack b i) = stack b (i+1) := by
  induction i using stack.induct with
  | case4 n ih => exact congrArg E ih
  | _ => cases b <;> rfl

theorem options (b i) : Peak.outcomes (stack b i) = [stack b i,stack b (i+1)] := by
  induction i using stack.induct with
  | case4 n ih =>
    change ((Peak.outcomes (stack b n)).map (app (var 0)) ++ []).map lam = _
    rw [ih]
    rfl
  | _ => cases b <;> rfl

theorem par (h : Par (stack b i) x) : ∃ j, x = stack b j ∧ i ≤ j ∧ j ≤ i+1 := by
  have m := Peak.covers h
  rw [options] at m
  rcases List.mem_cons.mp m with rfl|z
  · exact ⟨_,rfl,by omega,by omega⟩
  exact ⟨_,List.mem_singleton.mp z,by omega,by omega⟩

theorem unique (e : stack b i = stack c j) : b = c ∧ i = j := by
  induction i using stack.induct generalizing j with
  | case4 n ih =>
    match j with
    | 0 | 1 | 2 => contradiction
    | m+3 =>
      have f : E (stack b n) = E (stack c m) := e
      obtain ⟨rfl,rfl⟩ := ih (app.inj (lam.inj f)).2
      exact ⟨rfl,rfl⟩
  | _ =>
    match j with
    | m+3 => contradiction
    | 0 | 1 | 2 => cases b <;> cases c <;> first | exact ⟨rfl,rfl⟩ | contradiction

theorem pairUnique (e : pair b i j = pair c k l) : b = c ∧ i = k ∧ j = l :=
  ⟨(unique (app.inj e).1).1,(unique (app.inj e).1).2,(unique (app.inj e).2).2⟩

theorem peel (b i j) : Head (pair b (i+3) j) (pair (!b) j i) := by
  unfold pair
  rw [Bool.not_not]
  exact swap (closed b i) _

theorem tick (b i j) : star (pair b (i+3) j) = pair (!b) (j+1) (i+1) := by
  unfold pair
  rw [Bool.not_not,stack,Delay.develop (x := stack b i) (by rw [develop]; exact closed _ _),
    develop,develop]

theorem wait (h : i < 3) (b j) : star (pair b i j) = pair b (i+1) (j+1) := by
  unfold pair
  rw [← develop,← develop (!b)]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> rfl

end FrontierResearch.LayersLine
