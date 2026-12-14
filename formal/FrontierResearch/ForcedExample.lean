import FrontierResearch.ForcedSuffix

/-! The forced suffixes refute a uniform local bypass. The conversion classes themselves all satisfy finite avoidance. -/
namespace FrontierResearch.Forced
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
open Ray (stage)
open Root (Member)
open Diagonal (size Closed ClosedAt)
open Delay (constSub anyScope)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v w a b t f g : Tm} {n m k i j : Nat} {l d : List Tm}

open Marker (Rooted)

theorem counterexample (m) :
    ∃ f u, Closed f ∧ Rooted f ∧ Periodic f ∧ Infinite f ∧ Traps f [f] ∧ EscapeAt f ∧
      Wide f ∧ u ≠ f ∧ Suffix f (m+2) u ∧
      (∀ n, ∃ s, Member f s ∧ n < size s ∧ s ≠ f ∧ Origins.Along [f] s u) ∧
      (∀ t, Path Inner f t → t ≠ f → ¬ Avoid [f] u t) := by
  have a : Rooted (hit m) := ⟨_,_,rfl⟩
  refine ⟨hit m,source m,⟨closedE (closedU _ _),closedK _⟩,a,
    ⟨_,periodic (m := m) (Nat.le_refl _) 0⟩,infinite m,trap m,escape m,wide m,
    fun e => notRoot m (m+1) (e.symm ▸ a : Rooted (source m)),forced m (m+1),?_,?_⟩
  · intro n
    refine ⟨_,member (m := m) (Nat.le_succ (m+1)) n,large _ _ _,?_,approach m n⟩
    intro e
    exact distinct m n (app.inj (lam.inj (app.inj e).1)).2
  exact fun _ h i => (forced m (m+1)).blocks (internal a h) i

end FrontierResearch.Forced
