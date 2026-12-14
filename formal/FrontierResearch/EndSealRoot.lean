import FrontierResearch.EndSealEscape

/-! It suffices to decide the geometric question in classes having
a closed periodic term with a redex at the root. -/
namespace FrontierResearch.Ends.Seal
open Beta Tm Strategy Cofinal Protect Block Diagonal
open Tail (G)
open Ray (stage develops)
open Root (Member)
variable {x y u v t a b r m : Tm} {k i j : Nat} {l : List Tm}

def ClosedRoots := ∀ b a, Closed (app (lam b) a) → Periodic (app (lam b) a) →
  Infinite (app (lam b) a) → EscapeAt (app (lam b) a)

theorem reduce (c : ClosedRoots) (n : Nat) (b a : Tm)
    (z : ClosedAt n (app (lam b) a)) (p : Periodic (app (lam b) a))
    (d : Infinite (app (lam b) a)) : EscapeAt (app (lam b) a) := by
  induction n generalizing b a with
  | zero => exact c _ _ z p d
  | succ k ih =>
    obtain ⟨m,h,e⟩ := marker (size (app (lam b) a))
    have q : Test (app (lam b) a) k m := ofSize p z h e
    apply reflect q
    exact ih _ _ (smaller h z) (sendMember h k (show Member (app (lam b) a) _
      from ⟨refl G _,p⟩)).2 (infinite q d)

theorem criterion : EscapeCondition ↔ ClosedRoots := by
  refine ⟨fun h _ _ _ _ e => h _ e,fun c => Root.criterion.mpr ?_⟩
  intro b a
  exact reduce c _ b a ((Proper.least _ _).mpr (Nat.le_refl _))

theorem sufficient (c : ClosedRoots) : ProtectBeta.Goal := Ends.sufficient (criterion.mpr c)

theorem obstruction (n : ¬ ProtectBeta.Goal) :
    ∃ b a, Closed (app (lam b) a) ∧ Periodic (app (lam b) a) ∧
      Infinite (app (lam b) a) ∧ ¬ EscapeAt (app (lam b) a) := by
  apply Classical.byContradiction
  intro q
  exact n (sufficient fun b a c p d => Classical.byContradiction fun f =>
    q ⟨b,a,c,p,d,f⟩)

end FrontierResearch.Ends.Seal
