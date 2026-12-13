import FrontierResearch.Bounds
import FrontierResearch.MeetingTime

/-! Older template interfaces. These are audited separately from the
aggregate theorem on arithmetic syntax codes. -/
namespace FrontierResearch
open Beta
/- Separate checks for the uniform template interface of the first release. -/
theorem noConfluenceFunction :
    ¬ ∃ H, Diagonal.Computable H ∧
      ∀ x y, Converts x y → Multi x (H x y) ∧ Multi y (H x y) := by
  rintro ⟨H,eff,sel⟩
  apply Diagonal.noSelector H eff
  rintro x y _ _ ⟨z,xz,yz⟩
  exact sel x y (joinConversion ⟨_,xz,yz⟩)

/-- Statement 4 with total recursive programs on codes. The earlier
realizer formulation above is a lemma, proved independently of the compiler. -/
theorem noRecursiveConfluenceFunction :
    ¬ ∃ H, Recursive.OnPairs H ∧
      ∀ x y, Converts x y → Multi x (H x y) ∧ Multi y (H x y) := by
  rintro ⟨H,eff,sel⟩
  exact noConfluenceFunction ⟨H,Recursive.pairProgram eff,sel⟩

end FrontierResearch
