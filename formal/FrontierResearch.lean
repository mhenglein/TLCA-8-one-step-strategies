import FrontierResearch.Controls
import FrontierResearch.Strengthening
import FrontierResearch.Bounds

/-! The four statements in TLCA order. Iteration starts at zero.
Conversion is the reflexive transitive closure of a single step either way. -/
namespace FrontierResearch
open Beta Cofinal Enumeration

theorem cofinalReduction :
    (∀ x, ((∀ y, ¬ Step x y) ∧ Strategy.A x = x) ∨ Step x (Strategy.A x)) ∧
    (∀ x y, Multi x y → ∃ n, Multi y (System.iterate Strategy.A x n)) :=
  ⟨Strategy.oneStep,fun _ _ => Strategy.cofinal⟩

theorem commonReduct :
    (∀ x, Step x (Joining.C x) ∨ Step (Joining.C x) x) ∧
    (∀ x y, Converts x y →
      ∃ m n z, System.iterate Joining.C x m = z ∧ System.iterate Joining.C y n = z ∧
        Multi x z ∧ Multi y z) :=
  ⟨Joining.oneStep,fun _ _ => Joining.churchRosser⟩

theorem conversionClass :
    (∀ x, Step x (E x) ∨ Step (E x) x) ∧
    (∀ x, ∃ s, Converts x s ∧ ∀ y, Converts x y → ∃ n, System.iterate E s n = y) :=
  ⟨Enumeration.oneStep,enumerates⟩

theorem noConfluenceFunction :
    ¬ ∃ H, Diagonal.Computable H ∧
      ∀ x y, Converts x y → Multi x (H x y) ∧ Multi y (H x y) := by
  rintro ⟨H,eff,sel⟩
  apply Diagonal.noSelector H eff
  rintro x y _ _ ⟨z,xz,yz⟩
  exact sel x y ((converted xz).trans (graph.reverse (converted yz)))

/-- Statement 4 with total recursive programs on codes. The earlier
realizer formulation above is a lemma, proved independently of the compiler. -/
theorem noRecursiveConfluenceFunction :
    ¬ ∃ H, Recursive.OnPairs H ∧
      ∀ x y, Converts x y → Multi x (H x y) ∧ Multi y (H x y) := by
  rintro ⟨H,eff,sel⟩
  exact noConfluenceFunction ⟨H,Recursive.pairProgram eff,sel⟩

end FrontierResearch
