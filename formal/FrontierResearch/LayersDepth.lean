import FrontierResearch.LayersDepthBound
import FrontierResearch.LayersMap

/-! Greedy development erases to a parallel contraction. Increasing every
budget first selects every original redex and gives the full star. -/
namespace FrontierResearch.Layers

theorem greedy_erase (t : Credit) : Beta.Par t.erase (greedy t).erase := by
  induction t with
  | var => exact .var _
  | lam _ _ ih => exact .lam ih
  | app d f a ihf iha =>
    cases f with
    | var | app => exact .app ihf iha
    | lam q b =>
      cases q with
      | zero => exact .app ihf iha
      | succ q =>
        change Beta.Par _ (LT.contract min Nat.pred d (q+1) (greedy b) (greedy a)).erase
        rw [LT.erase_contract]
        cases ihf with
        | lam h => exact .beta h iha

theorem advance_erase (t : Credit) : (advance t).erase = Beta.star t.erase := by
  induction t with
  | var => rfl
  | lam _ _ ih => exact congrArg Beta.Tm.lam ih
  | app d f a ihf iha =>
    cases f with
    | var | app => exact congr (congrArg Beta.Tm.app ihf) iha
    | lam q b =>
      change Beta.Tm.lam (advance b).erase = Beta.Tm.lam (Beta.star b.erase) at ihf
      change (LT.contract min Nat.pred (d+1) (q+1) (advance b) (advance a)).erase = _
      rw [LT.erase_contract,Beta.Tm.lam.inj ihf,iha]
      rfl

end FrontierResearch.Layers
