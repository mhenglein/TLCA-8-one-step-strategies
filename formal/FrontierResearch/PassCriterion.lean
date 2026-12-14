import FrontierResearch.PassRead

/-! Testing avoidance at closed periodic root redexes of exact weak head period two already tests the global condition. -/
namespace FrontierResearch.Passage
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b c f g t : Tm} {n m k i j : Nat}
open Diagonal (size ClosedAt Closed)
open Seal (put fill binder unchanged)
open Ray (stage develops)
open Root (Member)
variable {l : List Tm}

namespace Cycle

def Two (x : Tm) := ∃ y, Head x y ∧ Head y x ∧ x ≠ y

def TwoRoots := ∀ b a, Closed (lam b ⬝ a) → Periodic (lam b ⬝ a) →
  Two (lam b ⬝ a) → Infinite (lam b ⬝ a) → EscapeAt (lam b ⬝ a)

theorem test (c : Closed a) (p : Periodic a) :
    Closed (fill 0 a second) ∧ Periodic (fill 0 a second) ∧ Two (fill 0 a second) := by
  obtain ⟨d,e,_⟩ := fullCycle a
  have z : Closed Z := ⟨⟨by unfold ClosedAt; decide,by unfold ClosedAt; decide⟩,
    by unfold ClosedAt; decide⟩
  have g : Closed (fill 0 a first) := ⟨⟨z,c⟩,z⟩
  have h := combine linear often period.2 (show Member a a from ⟨refl G _,p⟩)
  exact ⟨Seal.within g (headRed (.one d)),h.2,_,e,d,by
    change (lam _ ⬝ _) ≠ (_ ⬝ _ ⬝ _)
    intro eq
    cases eq⟩

theorem criterion : EscapeCondition ↔ TwoRoots := by
  refine ⟨fun h _ _ _ _ _ r => h _ r,fun e => Seal.criterion.mpr ?_⟩
  intro b a c p r
  let t := lam b ⬝ a
  obtain ⟨g,h,m⟩ := test c p
  have i := (unbounded t).mpr r
  have f := down G (headRed (.one (fullCycle t).1))
  exact (transfer t).mp (Root.earlier (e _ _ g h m (Root.more i f)) f)

theorem sufficient (h : TwoRoots) : ProtectBeta.Goal := Ends.sufficient (criterion.mpr h)


end Cycle

end FrontierResearch.Passage
