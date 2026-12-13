import FrontierResearch.ProperBound
import FrontierResearch.SwitchDiagonal

/-! The numerical switch branches even after erasing all stationary
edges. No total Boolean comparison is correct on this smaller domain. -/
namespace FrontierResearch.Proper
open Beta Tm Strategy Enumeration DirectedBeta Diagonal Eff
open Switch (G layer mode fork left right stepG Decider)
local infixl:70 " ⬝ " => Tm.app

theorem changing (a n x y) : Fork (fork a n x y) := by
  have p : Step (fork a n x y)
      (beta (lam (mode (var 1) (var 0) ⬝ (G ⬝ var 1 ⬝ var 0))) a ⬝ n ⬝ x ⬝ y) :=
    .appLeft (.appLeft (.appLeft (.root _ _)))
  have q : Step (fork a n x y) (layer (layer G) ⬝ a ⬝ n ⬝ x ⬝ y) :=
    .appLeft (.appLeft (.appLeft (.appLeft (.lam (.lam
      (.appRight (.appLeft (.appLeft stepG))))))))
  exact ⟨_,_,⟨p,by intro e; cases e⟩,⟨q,by intro e; cases e⟩,by intro e; cases e⟩

def Pair (x y : Tm) := Closed x ∧ Closed y ∧ RecurrentTerm x ∧ RecurrentTerm y ∧
  Fork x ∧ Fork y ∧ x ≠ y

theorem against {t} (e : Decider t) :
    ∃ x y, Pair x y ∧ (Converts x y ↔ t x y = false) := by
  obtain ⟨a,n,⟨c,d,r,s,_,_,ne⟩,k⟩ := Switch.againstAt e
  exact ⟨left a n,right a n,⟨c,d,r,s,changing _ _ _ _,changing _ _ _ _,ne⟩,k⟩

theorem far (b : Nat → Nat → Nat) (hb : Recursive.Binary b) :
    ∃ x y, Pair x y ∧ Converts x y ∧
      ∀ z, z ∈ Protect.ball betaSystem x (b (TreeCode.encode x) (TreeCode.encode y)) →
        z ∉ Protect.ball betaSystem y (b (TreeCode.encode x) (TreeCode.encode y)) := by
  let r (x y : Tm) := b (TreeCode.encode x) (TreeCode.encode y)
  have d : Decider (compareAt r).close :=
    Protect.effectiveNear _ Tail.dev (limit := r) fun a c => a.num.binary c.num hb
  obtain ⟨x,y,p,e⟩ := against d
  have n : (compareAt r).close x y = false := by
    cases m : (compareAt r).close x y with
    | false => rfl
    | true =>
      obtain ⟨z,a,c⟩ := (compareAt r).sound x y m
      have u := e.mp ((converted (expand a)).trans (graph.reverse (converted (expand c))))
      exact m.symm.trans u
  refine ⟨x,y,p,e.mpr n,fun z a c => ?_⟩
  have k : (compareAt r).close x y = true := List.any_eq_true.mpr ⟨z,a,decide_eq_true c⟩
  simp [k] at n

end FrontierResearch.Proper
