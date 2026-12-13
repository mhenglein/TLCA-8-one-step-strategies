import FrontierResearch.LiftHeadEscape
import FrontierResearch.CountControls

/-! Check both hypotheses independently. The finite example has a
genuine three-phase cycle. The two infinite examples differ on
internal finiteness. -/
namespace FrontierResearch.LiftHead
open Count
open Beta Tm Cofinal Strategy
variable {x y z u v w a b t : Tm}
open Protect Block Ends
open Tail (G)
open Ray (stage develops targets)
variable {l : List Tm}

open Diagonal

theorem chain : Infinite (point 0) ∧ Narrow (point 0) ∧ EscapeAt (point 0) :=
  ⟨Chain.infinite,narrowChain,escapeAt Chain.infinite narrowChain⟩

theorem families : Infinite (app L (point 0)) ∧ ¬ Narrow (app L (point 0)) := by
  refine ⟨fun l => ?_,fun h => h _ (.nil _) wide.2.2⟩
  obtain ⟨t,r,p,k⟩ := wide.2.2 l
  exact ⟨_,down G (insideRed r),p,k⟩

theorem finite (b : Root.All x l) :
    Narrow x ∧ Caught x ∧ ¬ Infinite x ∧ ¬ EscapeAt x := by
  refine ⟨fun u r h => ?_,⟨l,fun t e => ⟨t,b _ e,.nil _⟩⟩,fun a => Root.large a b,fun c => ?_⟩
  · obtain ⟨t,e,p,k⟩ := h l
    exact k (b _ ⟨down G (r.trans (insideRed e)),p⟩)
  obtain ⟨t,e,p,k,_⟩ := c l
  exact k (b _ ⟨e,p⟩)

theorem triple :
    Period Phase.a 2 ∧ star Phase.a ≠ Phase.a ∧ stage Phase.a 2 ≠ Phase.a ∧
    Narrow Phase.a ∧ Caught Phase.a ∧ ¬ Infinite Phase.a ∧ ¬ EscapeAt Phase.a := by
  refine ⟨Phase.triple.1,by decide,by decide,?_⟩
  obtain ⟨l,_,g⟩ := Phase.oneCycle
  have u : Almost (fun t => ∀ c ∈ l, Periodic t → ¬ Phase.Around t c) :=
    Almost.all (P := fun c t => Periodic t → ¬ Phase.Around t c) fun c _ => avoidsPhase c
  obtain ⟨k,f⟩ := u
  apply finite (l := k)
  intro t h
  obtain ⟨c,m,i⟩ := g t h.1 h.2
  exact Classical.byContradiction fun b => f t b c m h.2 i

end FrontierResearch.LiftHead
