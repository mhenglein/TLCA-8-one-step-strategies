import FrontierResearch.ForcedSpine

/-! Take h = m+3. The base grows one layer in h forced steps. -/
namespace FrontierResearch.Forced
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
open Ray (stage)
open Root (Member)
open Diagonal (size Closed ClosedAt)
open Delay (constSub anyScope)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v w a b t f g : Tm} {n m k i j : Nat} {l d : List Tm}

def V (k n) := push (var k) (var k) n

theorem neutral (k n) (b) : V k n ≠ lam b := by
  cases n <;> simp [V,push]

theorem normalV (k n) : Normal (V k n) := by
  have p : Normal (var k) := ⟨rfl,rfl⟩
  induction n with
  | zero => exact p
  | succ n ih => exact ih.apply p (neutral _ _)

theorem scopeV (n) (h : k < i) : ClosedAt i (V k n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ⟨ih,h⟩

theorem replaceV (σ k n) : subst σ (V k n) = push (σ k) (σ k) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· ⬝ σ k) ih

def E (m) (x : Tm) := lam (V 0 (m+1) ⬝ x)
def core (m) := lam (E m (V 1 (m+3)))
def R (m) := binders (m+2) (core m)
def U (m i) := push (binders i (core m)) (R m) (i+1)
def B (m) := U m (m+2)

theorem closedCore (m) : Closed (core m) := ⟨scopeV _ (by decide),scopeV _ (by decide)⟩
theorem normalCore (m) : Normal (core m) :=
  ((normalV 0 (m+1)).apply (normalV 1 (m+3)) (neutral _ _)).bind.bind
theorem normalR (m) : Normal (R m) := normalBind (normalCore _) _
theorem closedR (m) : Closed (R m) := closedBind (closedCore _) _

theorem closedU (m i) : Closed (U m i) := by
  suffices ∀ j, Closed (push (binders i (core m)) (R m) j) from this _
  intro j
  induction j with
  | zero => exact closedBind (closedCore _) _
  | succ _ ih => exact ⟨ih,closedR _⟩

theorem closedE (h : Closed x) : Closed (E m x) := ⟨scopeV _ (by decide),anyScope h _⟩

theorem earlier (m i) : Sole (U m (i+1)) (U m i) :=
  skip (normalCore _) (closedCore _) (normalR _) _ _

theorem final (m) : Sole (U m 0) (E m (B m)) := by
  have h := Sole.root (normalCore m) (normalR m)
  change Sole (U m 0) (lam (subst (up (betaSub (R m))) (V 0 (m+1)) ⬝
    subst (up (betaSub (R m))) (V 1 (m+3)))) at h
  rw [replaceV,replaceV,show up (betaSub (R m)) 1 = R m from
    Numerals.shift_closed (closedR m)] at h
  exact h

theorem basePath (m i) : Path Head (U m i) (E m (B m)) := by
  induction i with
  | zero => exact .one (final m).head
  | succ i ih => exact .cons (earlier m i).head ih

theorem toPhase (m) (p : i ≤ m+2) : Path Head (B m) (U m i) := by
  suffices ∀ j, i ≤ j → Path Head (U m j) (U m i) from this _ p
  intro j l
  induction l with
  | refl => exact .nil _
  | step _ ih => exact .cons (earlier _ _).head ih

end FrontierResearch.Forced
