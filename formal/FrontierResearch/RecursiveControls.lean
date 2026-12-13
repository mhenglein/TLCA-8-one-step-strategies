import FrontierResearch.RecursiveCompiler

/-! Controls for the numerical rules and their translation. -/
namespace FrontierResearch.Recursive
variable {n : Nat}

/-- Search past one positive test and stop at zero. -/
def firstOne (n : Nat) : Code n := .mu (.recn (constant n 1) .zero)

theorem firstOneRun (x : Args n) : run (firstOne n) x 1 := by
  rw [firstOne,run]
  apply Search.next (v := 0)
  · rw [run]
    exact Iterate.start (constantRun 1 x)
  · apply Search.stop
    rw [run]
    exact Iterate.more (Iterate.start (constantRun 1 x)) (by rw [run])

/-- A test returning 1 at every index cannot yield a result. -/
theorem diverges (x : Args n) (y : Nat) : ¬ run (.mu (constant (n+1) 1)) x y := by
  rw [run]
  suffices ∀ i z, Search (fun j => run (constant (n+1) 1) (push j x)) i z → False from this 0 y
  intro i z h
  induction h with
  | stop e => cases deterministic _ _ _ _ e (constantRun 1 _)
  | next _ _ ih => exact ih

/-- There is a zero at index 1 but no defined answer at index 0. -/
theorem cannotSkip (y : Nat) :
    ¬ Search (fun j r => j = 1 ∧ r = 0) 0 y := by
  intro h
  cases h with
  | stop e | next e _ => cases e.1

open Beta Tm Diagonal

theorem constantOnPairs (t : Tm) : OnPairs (fun _ _ => t) :=
  totalConstant 4 (number t).val

/-- Both input positions matter. Recursion is on m and starts from n. -/
theorem translatedPlus (m n : Nat) :
    Multi (app (app (translated plus).val (numeral m)) (numeral n)) (numeral (n+m)) :=
  represents plus (push m (fun _ => n)) (plusRun _)

/-- The search translation takes the recursive branch before it can return. -/
theorem translatedSearch (m : Nat) :
    Multi (app (translated (firstOne 1)).val (numeral m)) (numeral 1) :=
  represents (firstOne 1) (fun _ => m) (firstOneRun _)

end FrontierResearch.Recursive
