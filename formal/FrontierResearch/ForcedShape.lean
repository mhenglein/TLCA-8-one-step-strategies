import FrontierResearch.ForcedPeel

/-! All reducts, including arbitrary interleavings of peeling and growth. -/
namespace FrontierResearch.Forced
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
open Ray (stage)
open Root (Member)
open Diagonal (size Closed ClosedAt)
open Delay (constSub anyScope)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v w a b t f g : Tm} {n m k i j : Nat} {l d : List Tm}

inductive Stack (m : Nat) : Tm → Prop where
  | bare {i : Nat} (p : i ≤ m+2) : Stack m (U m i)
  | more {x : Tm} (p : Stack m x) : Stack m (E m x)

theorem Stack.closed (p : Stack m x) : Closed x := by
  induction p with
  | bare => exact closedU _ _
  | more _ ih => exact closedE ih

theorem Stack.step (p : Stack m x) (e : Step x y) : Stack m y := by
  induction p generalizing y with
  | @bare i h =>
    cases i with
    | zero => rw [(final m).only e]; exact .more (.bare (Nat.le_refl _))
    | succ i => rw [(earlier m i).only e]; exact .bare (by omega)
  | more h ih =>
    cases e with
    | lam g =>
      cases g with
      | appLeft r => exact ((normalV _ _).no r).elim
      | appRight r => exact .more (ih r)

inductive Form (m : Nat) : Tm → Prop where
  | outer {x : Tm} (p : Stack m x) : Form m (x ⬝ K m)
  | queue {x : Tm} {i : Nat} (h : i ≤ m) (p : Stack m x) : Form m (Q m i ⬝ x)
  | ready {x : Tm} (p : Stack m x) : Form m (last m ⬝ x)

theorem Form.step (p : Form m x) (e : Step x y) : Form m y := by
  cases p with
  | outer s =>
    cases e with
    | appLeft g => exact .outer (s.step g)
    | appRight g => exact ((normalK _).no g).elim
    | root =>
      cases s with
      | more a =>
        rw [Head.unique (.root _ _) (peelE _ a.closed)]
        exact .queue (Nat.le_refl _) a
  | @queue x i h s =>
    cases e with
    | appRight g => exact .queue h (s.step g)
    | appLeft g =>
      cases i with
      | zero => rw [(lastQ m).only g]; exact .ready s
      | succ i => rw [(skipQ m i).only g]; exact .queue (by omega) s
  | ready s =>
    cases e with
    | appRight g => exact .ready (s.step g)
    | appLeft g =>
      have j : Normal (last m) :=
        Normal.bind (Normal.apply (f := var 0) ⟨rfl,rfl⟩ (normalK _) (by simp))
      exact (j.no g).elim
    | root =>
      rw [Head.unique (.root _ _) (endQ _ _)]
      exact .outer s

theorem shape (r : G.Red (hit m) t) : Form m t := by
  apply r.snocInd (motive := Form m) (Form.outer (.more (.bare (Nat.le_refl _))))
  exact fun _ _ _ s e => s.step (Ray.single e)

end FrontierResearch.Forced
