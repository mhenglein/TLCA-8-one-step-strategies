import FrontierResearch.RayProgram
import FrontierResearch.ClockChecks

/-! Recurrent terms may have either kind of complete-development
sequence. In particular, a growing sequence need not escape recurrence. -/
namespace FrontierResearch.Ray
open Beta Tm Strategy Cofinal Tail Strict Enumeration Diagonal DirectedBeta Eff
open Clock (I)
local infixl:70 " ⬝ " => Tm.app

def arm := lam (lam (var 1 ⬝ var 1 ⬝ (var 0 ⬝ I ⬝ I)))
def seed := arm ⬝ arm
def layer := lam (seed ⬝ (var 0 ⬝ I ⬝ I))
def start := seed ⬝ I
def chain : Nat → Tm
  | 0 => I
  | n+1 => chain n ⬝ I

theorem closedStart : Closed start := by
  simp [Closed,ClosedAt,start,seed,arm,I]

theorem returnStart : RecurrentTerm start := by
  apply (certificate _).mpr
  change Multi (layer ⬝ I) start
  have a : Step (layer ⬝ I) (seed ⬝ (I ⬝ I ⬝ I)) := .root _ _
  have k : Step (I ⬝ I) I := .root _ _
  exact .tail (.tail (.tail (.refl _) a) (.appRight (.appLeft k))) (.appRight k)

theorem shrink (n : Nat) : star (chain (n+1)) = chain n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change star (chain (n+1)) ⬝ I = chain n ⬝ I
    rw [ih]

theorem grow (n : Nat) : stage start (n+2) = layer ⬝ chain (n+2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change star (stage start (n+2)) = _
    rw [ih]
    change layer ⬝ (star (chain (n+2)) ⬝ I ⬝ I) = _
    rw [shrink (n+1)]
    rfl

theorem count (n : Nat) : size (chain n) = 2+3*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [chain,size,I,ih]; omega

theorem growing : Fresh start := by
  intro h
  obtain ⟨t,r⟩ := often h
  obtain ⟨i,k,e⟩ := r (size t + 2)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
  rw [Nat.add_comm,grow] at e
  subst t
  rw [size,count] at k
  omega

theorem untagged : ¬ Clock.Tagged start := Clock.outside returnStart

theorem member : Proper.Fork (layer ⬝ I) := by
  refine ⟨seed ⬝ (I ⬝ I ⬝ I), lam (layer ⬝ (var 0 ⬝ I ⬝ I)) ⬝ I,
    ⟨.root _ _,by decide⟩,⟨.appLeft (.lam (.appLeft (.root _ _))),by decide⟩,by decide⟩

theorem repeats : Repeats Clock.G := ⟨2,0,rfl⟩

theorem infinite : Repeats Clock.G ∧
    (∀ i, Multi Clock.G (Clock.tick i) ∧ Multi (Clock.tick i) Clock.G) ∧
    ∀ i j, Clock.tick i = Clock.tick j → i = j :=
  ⟨repeats,fun i => ⟨Clock.start i, Clock.recurrent _ (Clock.start i)⟩,fun _ _ => Clock.different⟩

end FrontierResearch.Ray
