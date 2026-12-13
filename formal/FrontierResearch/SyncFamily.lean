import FrontierResearch.SyncHistory
import FrontierResearch.SyncAccess

/-! Apply the criterion at radius zero to the entire class. The stack around each base term comes from a test reducing to one variable. -/
namespace FrontierResearch.Sync
open Beta Tm Strategy Cofinal Protect Block Ends
open Tail (G)
open Ray (stage)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j : Nat} {l : List Tm}

open Clock (I)
open Ray (chain shrink count)
open Count Diagonal DirectedReturn

theorem along (n) : Path Head (base 0) (base n) := by
  induction n with
  | zero => exact .nil _
  | succ _ ih => exact ih.trans (progress _)

theorem join (n) : Root.Member (base 0) (peak n) := by
  have e : G.Red (peak n) (base n) := headRed (drop _ _)
  exact ⟨tr G (down G (headRed (along n))) (sym G (down G e)),0,stable _⟩

theorem recurrentBase : Recurrent G (base 0) := by
  have p := (join 0).2.recurs
  have r : G.Red (peak 0) (base 0) := headRed (drop _ _)
  exact fun _ h => (p _ (r.trans h)).trans r

theorem large (n) : n ≤ size (base n) := by
  rw [base,size,count]
  omega

theorem height (n x) : size x ≤ size (stack n x) := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.le_trans (by rw [size]; omega : size x ≤ size (chain n ⬝ x)) (ih _)

theorem driftBase : Drifts (base 0) := by
  apply drift
  intro l
  obtain ⟨n,b⟩ := Context.limit l
  exact ⟨_,along n,fun h => Nat.not_lt_of_le (large _) (b _ h)⟩

theorem substChain (σ n) : subst σ (chain n) = chain n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change subst σ (chain n) ⬝ I = chain n ⬝ I
    rw [ih]

theorem substStack (σ n x) : subst σ (stack n x) = stack n (subst σ x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [stack,ih,subst,substChain]; rfl

theorem closePath (n) : Touch 0 (base 0) (peak n) := by
  refine ⟨_,along n,?_⟩
  have a := select (headRed (drop (n+1) (var 0))) (fun _ => base n)
  rw [substStack] at a
  exact a

theorem unbounded :
    ∀ l : List Tm, ∃ t, Root.Member (base 0) t ∧ Touch 0 (base 0) t ∧ t ∉ l := by
  intro l
  obtain ⟨n,b⟩ := Context.limit l
  exact ⟨_,join n,closePath n,fun h =>
    Nat.not_lt_of_le (Nat.le_trans (large n) (height (n+1) (base n))) (b _ h)⟩

theorem family : Closed (base 0) ∧ Recurrent G (base 0) ∧ Drifts (base 0) ∧
    Infinite (base 0) ∧ EscapeAt (base 0) := by
  refine ⟨(Proper.least _ _).mpr (by decide),recurrentBase,driftBase,?_,
    sufficient recurrentBase driftBase (refl G _) 0 unbounded⟩
  intro l
  obtain ⟨t,p,_,h⟩ := unbounded l
  exact ⟨t,p.1,p.2,h⟩

end FrontierResearch.Sync
