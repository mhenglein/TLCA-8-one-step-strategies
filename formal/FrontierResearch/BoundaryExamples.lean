import FrontierResearch.BoundaryCode
import FrontierResearch.BoundaryPair
import FrontierResearch.SourcesExamples
import FrontierResearch.EndChainTail

/-! The image needs parallel successors. Simply dropping the return condition also fails. -/
namespace FrontierResearch.Boundary
open Beta Tm Cofinal Strategy Protect Block Ends
open Tail (G)
open Ray (stage)
open Context (ClearCycle)
open Sources (Many Pred)
open Ends.Root (Member)
variable {x y z w t s u v : Tm} {n : Nat} {l : List Tm}

/-- The deletion has a unique eligible term although all of its
ordinary successors are transient. -/
theorem chain :
    (∀ t, Candidate [point 0] t ↔ t = point 1) ∧
    (∀ t, Step (point 0) t → ¬ Periodic t) := by
  have e : Touch (point 0) [point 0] :=
    ⟨point 0,Chain.member 0,inImage.mpr ⟨_,.head _,par_refl _⟩⟩
  have only (t : Tm) (a : Candidate [point 0] t) : t = point 1 := by
    obtain ⟨u,i,p⟩ := inImage.mp a.1
    obtain rfl := List.mem_singleton.mp i
    obtain ⟨n,rfl⟩ := Chain.classify (down G (toPath (par_imp_multi p))) a.2.1
    have b := (Chain.edges.mp p).2
    have j : n ≠ 0 := by
      rintro rfl
      exact a.out (.head _)
    rw [show n = 1 by omega]
  obtain ⟨s,_,c,_⟩ := oneSource (Chain.condition (refl G _)) _ e
  rw [only s c] at c
  exact ⟨fun t => ⟨only t,fun h => h.symm ▸ c⟩,fun _ => Phase.noFirst⟩

theorem empty (t : Tm) : ¬ Candidate [] t :=
  fun a => nomatch a.1

open Balls.Tower Sources.Test in
theorem stopped :
    Same G (P false) (P true) ∧
    (∀ i, P i ∈ image deleted ∧ Periodic (P i) ∧ P i ∉ deleted ∧ ¬ Live deleted (P i)) ∧
    ¬ ∃ t, Pred deleted (P false) t ∧ Pred deleted (P true) t := by
  refine ⟨sym G (linked true),fun i => ?_,disjoint⟩
  have e : Par (H (!i)) (P i) := by
    have h := par_star (par_refl (H (!i)))
    rwa [phaseH,Bool.not_not] at h
  refine ⟨inImage.mpr ⟨_,missing _,e⟩,periodic i,survives i,fun h => ?_⟩
  obtain ⟨t,j,p⟩ := h.many [P i]
  exact j (List.mem_singleton.mpr ((singleton i).mp p))

end FrontierResearch.Boundary
