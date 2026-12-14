import FrontierResearch.ForcedGrowth

/-! Finite exceptions consist of frames holding small closed stacks. -/
namespace FrontierResearch.Forced
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
open Ray (stage)
open Root (Member)
open Diagonal (size Closed ClosedAt)
open Delay (constSub anyScope)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v w a b t f g : Tm} {n m k i j : Nat} {l d : List Tm}

def small (m n : Nat) := (terms 0 n).flatMap fun x =>
  (x ⬝ K m) :: (last m ⬝ x) :: (List.range (m+1)).map (fun j => Q m j ⬝ x)

theorem detour (s : Form m t) (h : t ∉ small m n) :
    High n (point m n (m+2)) t := by
  have big {x} (a : Stack m x) (p : t ∈ (x ⬝ K m) :: (last m ⬝ x) ::
      (List.range (m+1)).map (fun j => Q m j ⬝ x)) : n ≤ size x :=
    Nat.le_of_not_gt fun b => h (List.mem_flatMap.mpr
      ⟨_,bounded a.closed (Nat.le_of_lt b),p⟩)
  cases s with
  | outer a => exact target a (big a (.head _))
  | queue l a =>
    exact reachQ a (big a (.tail _ (.tail _ (List.mem_map.mpr
      ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le l),rfl⟩)))) l
  | ready a =>
    have g := big a (.tail _ (.head _))
    exact (reachQ a g (Nat.zero_le _)).trans
      (byRight (.one (Ray.edge (lastQ _).head.step)) g)

theorem escape (m) : EscapeAt (hit m) := by
  intro l
  obtain ⟨n,g⟩ := limit l
  have e := member (m := m) (Nat.le_refl _) n
  refine ⟨_,e.1,e.2,fun j => Nat.lt_asymm (large _ _ _) (g _ j),
    small m n,fun t j c p => ?_⟩
  exact (detour (shape (reaches G p.recurs c)) j).avoid g

end FrontierResearch.Forced
