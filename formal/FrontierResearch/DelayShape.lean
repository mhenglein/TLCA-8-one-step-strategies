import FrontierResearch.DelayLimit

/-! All ordinary reducts are pairs of these components. Include D 0 for contraction of the innermost identity in C 0. -/
namespace FrontierResearch.Delay
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b c f g t : Tm} {n m k i j : Nat}
open Clock (I)
open Diagonal (Closed ClosedAt size substClosed)
open Ray (stage chain shrink count)
open Root (Member)
open DirectedReturn
variable {l : List Tm}

def D (i) := lam (E (var 1 ⬝ chain i ⬝ var 1)) ⬝ R

inductive Part : Tm → Prop where
  | base (n : Nat) : Part (B n)
  | half (n : Nat) : Part (D n)
  | more {u : Tm} : Part u → Part (E u)

theorem Part.closed (h : Part x) : Closed x := by
  induction h with
  | base => exact closedB _
  | half =>
    exact ⟨⟨Nat.zero_lt_succ _,⟨⟨Nat.lt_succ_self _,anyScope (closedChain _) _⟩,
      Nat.lt_succ_self _⟩⟩,closedR⟩
  | more _ ih => exact closedE ih

theorem noR (h : Step R x) : False :=
  List.not_mem_nil (show x ∈ [] from (mem_steps_iff_step _ _).mpr h)

theorem shortens (h : Step (chain n) x) : ∃ i, x = chain i := by
  cases n with
  | zero => exact (List.not_mem_nil (show x ∈ [] from (mem_steps_iff_step _ _).mpr h)).elim
  | succ i =>
    rcases Chain.argument (step_imp_par h) with r|r
    · exact ⟨_,r⟩
    exact ⟨_,r⟩

theorem baseStep (h : Step (B n) y) : Part y := by
  cases h with
  | appRight e => exact (noR e).elim
  | appLeft e =>
    cases e with
    | root =>
      have k : Head (B n) (beta (lam (E (var 1 ⬝ (var 2 ⬝ I) ⬝ var 1))) (chain n) ⬝ R) :=
        .left (.root _ _)
      rw [k.unique (headB n)]
      exact .half (n+1)
    | appLeft e => exact (noR e).elim
    | appRight e =>
      obtain ⟨_,rfl⟩ := shortens e
      exact .base _

theorem takeE (h : Step (E x) y) : ∃ v, Step x v ∧ y = E v := by
  cases h with
  | lam e =>
    cases e with
    | appLeft g => cases g
    | appRight g => exact ⟨_,g,rfl⟩

theorem halfStep (h : Step (D n) y) : Part y := by
  cases h with
  | root =>
    change Part (E (R ⬝ subst (up (betaSub R)) (chain n) ⬝ R))
    rw [constSub (closedChain n)]
    exact .more (.base _)
  | appRight e => exact (noR e).elim
  | appLeft e =>
    cases e with
    | lam e =>
      obtain ⟨_,g,rfl⟩ := takeE e
      cases g with
      | appRight f => cases f
      | appLeft f =>
        cases f with
        | appLeft j => cases j
        | appRight j =>
          obtain ⟨_,rfl⟩ := shortens j
          exact .half _

theorem Part.step (p : Part x) (e : Step x y) : Part y := by
  induction p generalizing y with
  | base => exact baseStep e
  | half => exact halfStep e
  | more h ih =>
    obtain ⟨_,g,rfl⟩ := takeE e
    exact .more (ih g)

end FrontierResearch.Delay
