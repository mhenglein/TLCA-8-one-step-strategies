import FrontierResearch.Diagonal

/-! Church's basic numerical programs and their reductions. -/
namespace FrontierResearch.Numerals
open Beta Tm Diagonal Boxes

def succ : Tm :=
  lam (lam (lam
    (app (var 1) (app (app (var 2) (var 1)) (var 0)))))

def predStep : Tm := lam (lam (app (var 0) (app (var 1) (var 3))))
def predBase : Tm := lam (var 1)
def predId : Tm := lam (var 0)

def pred : Tm :=
  lam (lam (lam
    (app (app (app (var 2) predStep) predBase) predId)))

def branch : Tm :=
  lam (lam (lam
    (app (app (var 2) (lam (var 1))) (var 1))))

theorem shiftAt_closed {d k t} (h : ClosedAt k t) : shiftAt d k t = t := by
  induction t generalizing k with
  | var i => simp [shiftAt, Nat.not_le_of_lt h]
  | lam b ih => simp [shiftAt, ih (k := k + 1) h]
  | app f a ihf iha => simp [shiftAt, ihf h.1, iha h.2]

theorem shift_closed {d t} (h : Closed t) : shift d t = t :=
  shiftAt_closed (d := d) (k := 0) h

def iterateApp (f a : Tm) : Nat → Tm
  | 0 => a
  | n+1 => app f (iterateApp f a n)

theorem substSpineTerm {σ : Nat → Tm} {a : Nat} {x u v : Tm} {n : Nat}
    (ha : σ a = u) (hx : subst σ x = v) :
    subst σ (spine a x n) = iterateApp u v n := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    simp only [spine, subst]
    rw [ha]
    change app u (subst σ (spine a x n)) = app u (iterateApp u v n)
    rw [ih]

theorem iterateVar (b : Nat) (y : Tm) (n : Nat) :
    iterateApp (var b) y n = spine b y n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterateApp, spine, ih]

theorem betaSubShift (f a : Tm) : subst (betaSub a) (shift 1 f) = f := by
  rw [shift_eq, sr]
  simpa [betaSub] using (sid f)

theorem betaSubIter (f a : Tm) (n : Nat) :
    subst (betaSub a) (iterateApp (shift 1 f) (var 0) n) = iterateApp f a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterateApp, subst]
    rw [betaSubShift, ih]

theorem predStepRun (g h : Tm) :
    Multi (app (app predStep g) h) (app h (app g (var 1))) := by
  have e : beta (app (var 0) (app (shift 1 g) (var 2))) h =
      app h (app g (var 1)) := by
    simp only [beta, subst]
    rw [betaSubShift]
    rfl
  rw [predStep, ← e]
  exact .tail (.tail (.refl _) (.appLeft (.root _ _))) (.root _ _)

theorem closedSucc : Closed succ := by
  simp [succ, Closed, ClosedAt]

theorem closedPred : Closed pred := by
  simp [pred, predStep, predBase, predId, Closed, ClosedAt]

theorem closedBranch : Closed branch := by
  simp [branch, Closed, ClosedAt]

theorem churchApply (n : Nat) (f a : Tm) :
    Multi (app (app (numeral n) f) a) (iterateApp f a n) := by
  have e : beta (subst (up (betaSub f)) (spine 1 (var 0) n)) a = iterateApp f a n := by
    rw [substSpineTerm (u := shift 1 f) (v := var 0) (by rfl) (by rfl)]
    exact betaSubIter f a n
  rw [← e]
  exact .tail (.tail (.refl _) (.appLeft (.root _ _))) (.root _ _)

theorem betaSucc (n : Nat) :
    beta (lam (lam
      (app (var 1) (app (app (var 2) (var 1)) (var 0))))) (numeral n) =
      lam (lam (app (var 1) (app (app (numeral n) (var 1)) (var 0)))) := by
  simp only [beta, subst, up, betaSub]
  rw [shift_closed (d := 1) (closedNumeral n),
    shift_closed (d := 1) (closedNumeral n)]
  simp [shift, shiftAt]

theorem succRun (n : Nat) :
    Multi (app succ (numeral n)) (numeral (n+1)) := by
  have start : Step (app succ (numeral n))
      (lam (lam (app (var 1) (app (app (numeral n) (var 1)) (var 0))))) := by
    rw [← betaSucc]
    exact .root _ _
  have r := churchApply n (var 1) (var 0)
  rw [iterateVar] at r
  exact Strategy.trans (.tail (.refl _) start) (((Multi.refl _).app r).lam.lam)

/-- Applying the n-fold iterator to f gives fⁿ x. One more iteration
with the identity then returns this value, implementing predecessor. -/
private theorem foldRun (n : Nat) :
    Multi (app (iterateApp predStep predBase n) (var 1))
      (spine 1 (var 0) n) := by
  induction n with
  | zero => exact .tail (.refl _) (.root _ _)
  | succ n ih =>
    exact Strategy.trans (predStepRun _ _) ((Multi.refl _).app ih)

theorem predRun (n : Nat) :
    Multi (app pred (numeral (n+1))) (numeral n) := by
  let v := numeral (n+1)
  have start : Step (app pred v)
      (lam (lam (app (app (app v predStep) predBase) predId))) := by
    have h := Step.root
      (lam (lam (app (app (app (var 2) predStep) predBase) predId))) v
    have c : Closed v := closedNumeral _
    simpa only [beta, subst, up, betaSub, shift_closed (d := 1) c,
      pred, predStep, predBase, predId,
      show shift 1 (var 0) = var 1 from rfl,
      show shift 1 (var 1) = var 2 from rfl,
      show shift 1 (var 2) = var 3 from rfl] using h
  refine Strategy.trans (.tail (.refl _) start) (Multi.lam (Multi.lam ?_))
  refine Strategy.trans ((churchApply (n+1) predStep predBase).app (.refl predId)) ?_
  exact Strategy.trans ((predStepRun _ predId).tail (.root _ _)) (foldRun n)

private theorem branchRun (n : Nat) {x y : Tm} (cx : Closed x) (cy : Closed y) :
    Multi (app (app (app branch (numeral n)) x) y)
      (iterateApp (lam y) x n) := by
  let b := app (app (var 2) (lam (var 1))) (var 1)
  have r : Multi (app (app (app branch (numeral n)) x) y)
      (beta (subst (up (betaSub x))
        (subst (up (up (betaSub (numeral n)))) b)) y) :=
    .tail (.tail (.tail (.refl _) (.appLeft (.appLeft (.root _ _))))
      (.appLeft (.root _ _))) (.root _ _)
  have sn (σ) : subst σ (numeral n) = numeral n :=
    substClosed (closedNumeral _) _ (by intros; omega)
  have sx (σ) : subst σ x = x := substClosed cx _ (by intros; omega)
  simp only [b, beta, subst, up, betaSub, shift_closed (d := 1) (closedNumeral n),
    shift_closed (d := 1) cx, shift_closed (d := 1) cy, sn, sx,
    show shift 1 (var 0) = var 1 from rfl] at r
  exact Strategy.trans r (churchApply n _ _)

theorem zeroRun {x y : Tm} (cx : Closed x) (cy : Closed y) :
    Multi (app (app (app branch (numeral 0)) x) y) x := by
  exact branchRun 0 cx cy

theorem posRun (n : Nat) {x y : Tm} (cx : Closed x) (cy : Closed y) :
    Multi (app (app (app branch (numeral (n+1))) x) y) y := by
  exact (branchRun (n+1) cx cy).tail (discard cy _)

end FrontierResearch.Numerals
