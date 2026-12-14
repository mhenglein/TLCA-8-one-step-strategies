import FrontierResearch.TrapExample

/-! The extra redex in U erases its argument under the binder. A root
contraction first leaves that redex intact and passes a copy of the input. -/
namespace FrontierResearch.LayersTrap
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Diagonal (size ClosedAt Closed)
open Tail (G)
open Ray (stage develops)
open Delay (E layers closedE closedLayers layerBound swap)
open Root (Member)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v t s : Tm} {i j n : Nat}

def R := lam (lam (var 0 ⬝ (var 1 ⬝ var 0 ⬝ var 1)))
def K := lam R
def B := R ⬝ K
def D (x) := K ⬝ x ⬝ K
def U := lam (var 0 ⬝ D (var 0))
def point (n) := layers (n+1) U ⬝ layers (n+1) B

theorem headB : Head B U := .root _ _
theorem headU (x) : Head (U ⬝ x) (x ⬝ D x) := .root _ _
theorem headD (x) : Head (D x) B := .left (.root _ _)
theorem body : Step U (E B) := .lam (.appRight (headD _).step)
theorem closedB : Closed B := by simp [Closed,ClosedAt,B,K,R]
theorem closedU : Closed U := by simp [Closed,ClosedAt,U,D,K,R]

inductive Stack : Tm → Prop where
  | base : Stack B
  | turn : Stack U
  | more {x : Tm} : Stack x → Stack (E x)

theorem Stack.closed (p : Stack x) : Closed x := by
  induction p with
  | base => exact closedB
  | turn => exact closedU
  | more _ ih => exact closedE ih

theorem Stack.next (p : Stack x) : Stack (star x) := by
  induction p with
  | base => exact .turn
  | turn => exact .more .base
  | more _ ih => exact .more ih

theorem Stack.step (p : Stack x) (h : Step x y) : Stack y := by
  induction p generalizing y with
  | base =>
    have e := List.mem_singleton.mp (show y ∈ [U] from (mem_steps_iff_step _ _).mpr h)
    exact e.symm ▸ Stack.turn
  | turn =>
    have e := List.mem_singleton.mp (show y ∈ [E B] from (mem_steps_iff_step _ _).mpr h)
    exact e.symm ▸ Stack.more .base
  | more _ ih =>
    obtain ⟨_,g,rfl⟩ := Delay.takeE h
    exact .more (ih g)

theorem noK (h : Step K x) : False :=
  List.not_mem_nil (show x ∈ [] from (mem_steps_iff_step _ _).mpr h)

theorem stepD (h : Step (D x) y) : y = B ∨ ∃ z, y = D z := by
  cases h with
  | appRight a => exact (noK a).elim
  | appLeft a =>
    cases a with
    | root => exact .inl rfl
    | appLeft b => exact (noK b).elim
    | appRight b => exact .inr ⟨_,rfl⟩

/-- No hypothesis on an erased payload is needed. -/
inductive Part : Tm → Prop where
  | stack {x : Tm} : Stack x → Part x
  | wrap (x : Tm) : Part (D x)

theorem Part.step (p : Part x) (h : Step x y) : Part y := by
  cases p with
  | stack a => exact .stack (a.step h)
  | wrap =>
    rcases stepD h with rfl | ⟨_,rfl⟩
    · exact .stack .base
    exact .wrap _

theorem Part.next (p : Part x) : Stack (star x) := by
  cases p with
  | stack a => exact a.next
  | wrap => exact .base

theorem shape (r : G.Red (point 0) t) : ∃ x y, t = x ⬝ y ∧ Part x ∧ Part y := by
  apply r.snocInd (motive := fun t => ∃ x y, t = x ⬝ y ∧ Part x ∧ Part y)
    ⟨_,_,rfl,.stack (.more .turn),.stack (.more .base)⟩
  rintro _ _ _ ⟨x,y,rfl,p,q⟩ e
  cases Ray.single e with
  | appLeft g => exact ⟨_,_,rfl,p.step g,q⟩
  | appRight g => exact ⟨_,_,rfl,p,q.step g⟩
  | root =>
    cases p with
    | stack a =>
      cases a with
      | turn => exact ⟨_,_,rfl,q,.wrap _⟩
      | more j =>
        rw [Head.unique (.root _ _) (swap j.closed _)]
        exact ⟨_,_,rfl,q,.stack j⟩

theorem images (p : Part x) (q : Part y) :
    ∃ u v, star (x ⬝ y) = u ⬝ v ∧ Stack u ∧ Stack v := by
  cases p with
  | wrap => exact ⟨_,_,rfl,.base,q.next⟩
  | stack a =>
    cases a with
    | base => exact ⟨_,_,rfl,.turn,q.next⟩
    | turn => exact ⟨_,_,rfl,q.next,.base⟩
    | more b => exact ⟨_,_,Delay.develop b.next.closed _,q.next,b.next⟩

theorem stackPair (m : Member (point 0) t) : ∃ x y, t = x ⬝ y ∧ Stack x ∧ Stack y := by
  obtain ⟨k,p⟩ := m.2
  obtain ⟨x,y,e,a,b⟩ := shape ((reaches G m.2.recurs m.1).trans (develops t k))
  have h : star (stage t k) = t := p
  rw [e] at h
  rw [← h]
  exact images a b

theorem twice (p : Stack x) : star (star x) = E x := by
  induction p with
  | base => rfl
  | turn => rfl
  | more _ ih => exact congrArg E ih

theorem flip (p : Stack x) (y) : star (star x ⬝ y) = star y ⬝ x := by
  cases p with
  | base => rfl
  | turn => exact Delay.develop (x := B) closedU _
  | more a =>
    rw [Delay.starE,Delay.develop a.next.next.closed,twice a]

end FrontierResearch.LayersTrap
