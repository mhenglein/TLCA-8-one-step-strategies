import FrontierResearch.MarkerSmall
import FrontierResearch.PassControls

/-! The selected argument can contain an applied marker. A permanently passive argument need never be passed. -/
namespace FrontierResearch.Marker
open Beta Tm Cofinal Strategy Protect Block Ends Count Context Passage
open Diagonal (size ClosedAt Closed)
open Tail (G)
open Seal (fill put binder unchanged)
open Root (Member)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b f g t : Tm} {k i j n m o : Nat}

open Passage.Cycle (Z first second)
open Clock (I)
def active := fill 0 applied first
def other := fill 0 applied second
def passive := Controls.omega ⬝ var 0

theorem only (r : G.Red active y) : y = active ∨ y = other := by
  apply r.snocInd (motive := fun z => z = active ∨ z = other) (.inl rfl)
  rintro _ v _ (rfl|rfl) j
  · exact .inr (List.mem_singleton.mp (show v ∈ [other] from
      (mem_steps_iff_step _ _).mpr (Ray.single j)))
  exact .inl (List.mem_singleton.mp (show v ∈ [active] from
    (mem_steps_iff_step _ _).mpr (Ray.single j)))

theorem depths : Depth 0 active 1 ∧ Depth 0 other 2 := by
  have z : Closed Z := ⟨⟨by unfold ClosedAt; decide,by unfold ClosedAt; decide⟩,
    by unfold ClosedAt; decide⟩
  have p : Depth 0 applied 0 := .left (.mark _) (Nat.zero_lt_succ _)
  exact ⟨.left (.right z p) z,
    .left (.lam (.left (.right (Nat.zero_lt_succ _) p.shift) (Nat.zero_lt_succ _))) z⟩

theorem exampleArgument :
    Linear 0 active ∧ FiniteBelow active ∧ ¬ Exposes 0 active ∧ ¬ Often 0 active ∧
    Linear 0 first ∧ Often 0 first := by
  have e : Linear 0 active := by
    intro z r
    rcases only r with rfl|rfl
    · exact depths.1.once
    exact depths.2.once
  have h : Bottom 0 1 active := by
    constructor
    · intro z r
      rcases only (headRed r) with rfl|rfl
      · exact .nil _
      exact .one (Cycle.backward.sub (put 0 applied))
    intro z r j d
    rcases only (headRed r) with rfl|rfl
    · exact Nat.le_of_eq (depths.1.unique d)
    exact (depths.2.unique d) ▸ (by decide : 1 ≤ 2)
  have l : FiniteBelow active := ⟨[active,other],fun y g => by simpa using only g⟩
  refine ⟨e,l,?_,?_,repeated h e (show Depth 0 applied 0 from
    .left (.mark _) (Nat.zero_lt_succ _)) (x := first)
      (by simp [ClosedAt,Cycle.first,Z]) (.left (.root _))⟩
  · rintro ⟨_,r,t⟩
    rcases only (headRed r) with rfl|rfl <;> exact t
  intro m
  obtain ⟨_,p,v⟩ := m _ (.nil _)
  rcases only (headRed p) with rfl|rfl
  · cases v with | left j => cases j with | left t => cases t
  cases v with | left j => cases j

theorem parked :
    Linear 0 passive ∧ FiniteBelow passive ∧ ¬ Exposes 0 passive ∧
    Head passive passive ∧ ¬ Often 0 passive ∧ ∀ y, G.Red passive y → ¬ Rooted y := by
  have e : ∀ y, G.Red passive y → y = passive := by
    intro y r
    apply r.snocInd (motive := fun z => z = passive) rfl
    rintro _ v _ rfl p
    exact List.mem_singleton.mp (show v ∈ [passive] from
      (mem_steps_iff_step _ _).mpr (Ray.single p))
  refine ⟨?_,⟨[passive],fun y r => List.mem_singleton.mpr (e _ r)⟩,?_,.left (.root _ _),?_,?_⟩
  · intro y r
    rw [e _ r]
    exact ⟨_,.right (by simp [Controls.omega,Residual.loop,Residual.delta,Residual.erase,ClosedAt]) (One.start _)⟩
  · rintro ⟨y,r,t⟩
    rw [e _ (headRed r)] at t
    exact t
  · intro m
    obtain ⟨y,r,v⟩ := m _ (.nil _)
    rw [e _ (headRed r)] at v
    cases v with | left j => cases j with | left t => cases t
  intro y r
  rw [e _ r]
  rintro ⟨_,_,g⟩
  cases g

end FrontierResearch.Marker
