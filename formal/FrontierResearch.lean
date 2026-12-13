import FrontierResearch.Positive
import FrontierResearch.Controls
import FrontierResearch.Strengthening
import FrontierResearch.Bounds
import FrontierResearch.TreeCode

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

/-- Conversion here needs no ranking function or enumeration algorithm. -/
theorem joinConverts {x y z} (u : Multi x z) (v : Multi y z) : Converts x y := by
  have forward : Converts x z := by
    clear v
    induction u with
    | refl => exact .nil _
    | tail _ e ih => exact ih.trans (.one (.inl e))
  have backward : Converts z y := by
    clear forward u
    induction v with
    | refl => exact .nil _
    | tail _ e ih => exact .cons (.inr e) ih
  exact forward.trans backward

/-- A single total recursive binary program on the bijective tree codes
must compute the output code on every pair, even nonconvertible ones. -/
def EffectiveOnCodes (H : Tm → Tm → Tm) :=
  ∃ F, Recursive.Binary F ∧
    ∀ x y, F (TreeCode.encode x) (TreeCode.encode y) = TreeCode.encode (H x y)

/-- Statement 4. The contradiction already occurs at a closed pair (x,B). -/
theorem noTotalSelector :
    ¬ ∃ H, EffectiveOnCodes H ∧
      ∀ x y, Converts x y → Multi x (H x y) ∧ Multi y (H x y) := by
  rintro ⟨H,⟨F,h,computes⟩,sel⟩
  apply TreeCode.noSelector
  refine ⟨F,h,?_⟩
  rintro x _ ⟨z,xz,bz⟩
  have p := joinConverts xz bz
  exact ⟨H x Diagonal.B,(sel _ _ p).1,(sel _ _ p).2,computes _ _⟩

/- Separate checks for the uniform template interface of the first release. -/
theorem noConfluenceFunction :
    ¬ ∃ H, Diagonal.Computable H ∧
      ∀ x y, Converts x y → Multi x (H x y) ∧ Multi y (H x y) := by
  rintro ⟨H,eff,sel⟩
  apply Diagonal.noSelector H eff
  rintro x y _ _ ⟨z,xz,yz⟩
  exact sel x y (joinConverts xz yz)

/-- Statement 4 with total recursive programs on codes. The earlier
realizer formulation above is a lemma, proved independently of the compiler. -/
theorem noRecursiveConfluenceFunction :
    ¬ ∃ H, Recursive.OnPairs H ∧
      ∀ x y, Converts x y → Multi x (H x y) ∧ Multi y (H x y) := by
  rintro ⟨H,eff,sel⟩
  exact noConfluenceFunction ⟨H,Recursive.pairProgram eff,sel⟩

/-- The three concrete witnesses and the impossibility statement share
one numerical notion of computation and one bijection on all terms. -/
theorem tlcaEight :
    (Eff.EffectiveStrategy Strategy.A ∧
      (∀ x, ((∀ y, ¬ Step x y) ∧ Strategy.A x = x) ∨ Step x (Strategy.A x)) ∧
      ∀ x y, Multi x y → ∃ n, Multi y (System.iterate Strategy.A x n)) ∧
    (Eff.EffectiveStrategy Joining.C ∧
      (∀ x, Step x (Joining.C x) ∨ Step (Joining.C x) x) ∧
      ∀ x y, Converts x y →
        ∃ m n z, System.iterate Joining.C x m = z ∧ System.iterate Joining.C y n = z ∧
          Multi x z ∧ Multi y z) ∧
    (Eff.EffectiveStrategy E ∧
      (∀ x, Step x (E x) ∨ Step (E x) x) ∧
      ∀ x, ∃ s, Converts x s ∧ ∀ y, Converts x y → ∃ n, System.iterate E s n = y) ∧
    (¬ ∃ H, EffectiveOnCodes H ∧
      ∀ x y, Converts x y → Multi x (H x y) ∧ Multi y (H x y)) := by
  obtain ⟨a,c,e,_⟩ := Eff.effectiveStrategies
  exact ⟨⟨a,cofinalReduction⟩,⟨c,commonReduct⟩,⟨e,conversionClass⟩,noTotalSelector⟩

end FrontierResearch
