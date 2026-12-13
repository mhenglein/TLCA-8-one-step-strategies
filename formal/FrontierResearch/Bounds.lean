import FrontierResearch.RecursiveControls
import FrontierResearch.Closed

/-! The numerical impossibility results use only Kleene's program schemes
as their computability hypothesis. No representation principle is assumed. -/
namespace FrontierResearch
open Beta Tm Diagonal Recursive

/-- Even a bound on the one-parameter family fails. -/
theorem noUnaryBound (g : Nat → Nat) (h : Unary g) :
    ∃ e, Closed (query e) ∧ Join (query e) B ∧
      ∀ z, Multi (query e) z → Multi B z → g e < size z := by
  obtain ⟨r,c,k⟩ := unaryProgram h
  exact defeatsSizeBound g r c k

/-- A term is supplied by its template and data index, just as for OnPairs. -/
def RecursiveBound (f : Tm → Nat) :=
  TotalRecursive (n := 2) (fun v => f (input (v 0) (v 1)))

theorem noRecursiveSizeBound (f : Tm → Nat) (h : RecursiveBound f) :
    ∃ x, Closed x ∧ Join x B ∧
      ∀ z, Multi x z → Multi B z → f x < size z := by
  obtain ⟨r,k⟩ := representTotal h
  exact defeatsAtB f (app r.val (numeral patternCode)) ⟨r.property,closedNumeral _⟩
    (fun e => k (push patternCode (fun _ => e)))

theorem fixedRight (H : Tm → Tm → Tm) (h : OnPairs H) :
    ∃ x, Closed x ∧ Join x B ∧
      ∀ z, Multi x z → Multi B z → size (H x B) < size z :=
  defeatsSelectorAtB H (pairProgram h)

/-- The closed-only interface uses a fixed default on ill-scoped inputs. -/
def extendClosed (H : Value → Value → Value) (x y : Tm) : Tm :=
  letI := ClosedVariants.Restricted.closedDec 0 x
  letI := ClosedVariants.Restricted.closedDec 0 y
  if h : Closed x ∧ Closed y then (H ⟨x,h.1⟩ ⟨y,h.2⟩).val else B

theorem noClosedSelector :
    ¬ ∃ H : Value → Value → Value, OnPairs (extendClosed H) ∧
      ∀ x y : Value, Join x.val y.val →
        Multi x.val (H x y).val ∧ Multi y.val (H x y).val := by
  rintro ⟨H,eff,sel⟩
  obtain ⟨x,c,j,small⟩ := fixedRight _ eff
  obtain ⟨u,v⟩ := sel ⟨x,c⟩ ⟨B,closedB⟩ j
  have impossible := small _ u v
  rw [extendClosed, dif_pos (And.intro c closedB)] at impossible
  exact (Nat.lt_irrefl _) impossible

end FrontierResearch
