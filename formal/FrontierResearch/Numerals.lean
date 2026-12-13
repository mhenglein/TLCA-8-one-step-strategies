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

theorem substSpine {σ : Nat → Tm} {a b : Nat} {x y : Tm} {n : Nat}
    (ha : σ a = var b) (hx : subst σ x = y) :
    subst σ (spine a x n) = spine b y n := by
  rw [substSpineTerm (σ := σ) (a := a) (x := x) (u := var b) (v := y)
    (n := n) ha hx, iterateVar]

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

theorem transMulti {a b c : Tm} (h : Multi a b) (k : Multi b c) : Multi a c :=
  Strategy.trans h k

theorem applyNumeralAt (n : Nat) :
    Multi (app (app (numeral n) (var 1)) (var 0)) (spine 1 (var 0) n) := by
  induction n with
  | zero =>
    exact .tail (.tail (.refl _) (.appLeft (.root _ _))) (.root _ _)
  | succ n _ih =>
    have e₁ : beta (lam (app (var 1) (spine 1 (var 0) n))) (var 1) =
        lam (app (var 2) (spine 2 (var 0) n)) := by
      simp only [beta, subst]
      have ha : up (betaSub (var 1)) 1 = var 2 := by
        simp [up, betaSub, shift, shiftAt]
      rw [substSpine (σ := up (betaSub (var 1))) (a := 1) (b := 2)
        (x := var 0) (y := var 0) ha (by rfl)]
      rw [ha]
    have e₂ : beta (app (var 2) (spine 2 (var 0) n)) (var 0) =
        app (var 1) (spine 1 (var 0) n) := by
      simp only [beta, subst]
      rw [substSpine (σ := betaSub (var 0)) (a := 2) (b := 1)
        (x := var 0) (y := var 0) (by rfl) (by rfl)]
      simp [betaSub]
    have h₁ : Step
        (app (app (lam (lam (app (var 1) (spine 1 (var 0) n)))) (var 1)) (var 0))
        (app (lam (app (var 2) (spine 2 (var 0) n))) (var 0)) := by
      exact e₁ ▸ .appLeft (.root _ _)
    have h₂ : Step
        (app (lam (app (var 2) (spine 2 (var 0) n))) (var 0))
        (app (var 1) (spine 1 (var 0) n)) := by
      exact e₂ ▸ .root _ _
    simpa [numeral, spine] using
      (.tail (.tail (.refl _) h₁) h₂ : Multi
        (app (app (lam (lam (app (var 1) (spine 1 (var 0) n)))) (var 1)) (var 0))
        (app (var 1) (spine 1 (var 0) n)))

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
  have h0 : Multi (app succ (numeral n))
      (lam (lam (app (var 1) (app (app (numeral n) (var 1)) (var 0))))) := by
    exact .tail (.refl _) (betaSucc n ▸ (by
      simpa [succ] using
        (Step.root (lam (lam
          (app (var 1) (app (app (var 2) (var 1)) (var 0))))) (numeral n))))
  have h1 : Multi
      (lam (lam (app (var 1) (app (app (numeral n) (var 1)) (var 0)))))
      (numeral (n+1)) := by
    simpa [numeral, spine] using
      (Multi.lam (Multi.lam ((Multi.refl (var 1)).app (applyNumeralAt n))))
  exact transMulti h0 h1

theorem churchApply (n : Nat) (f a : Tm) :
    Multi (app (app (numeral n) f) a) (iterateApp f a n) := by
  induction n with
  | zero =>
    exact .tail (.tail (.refl _) (.appLeft (.root _ _))) (.root _ _)
  | succ n _ih =>
    have e₁ : beta (lam (spine 1 (var 0) (n+1))) f =
        lam (iterateApp (shift 1 f) (var 0) (n+1)) := by
      simp only [beta, subst]
      rw [substSpineTerm (σ := up (betaSub f)) (a := 1) (x := var 0)
        (u := shift 1 f) (v := var 0) (n := n+1) (by rfl) (by rfl)]
    have e₂ : beta (iterateApp (shift 1 f) (var 0) (n+1)) a =
        iterateApp f a (n+1) := by
      exact betaSubIter f a (n+1)
    have h₁ : Step
        (app (app (lam (lam (app (var 1) (spine 1 (var 0) n)))) f) a)
        (app (lam (iterateApp (shift 1 f) (var 0) (n+1))) a) := by
      exact e₁ ▸ .appLeft (.root _ _)
    have h₂ : Step
        (app (lam (iterateApp (shift 1 f) (var 0) (n+1))) a)
        (iterateApp f a (n+1)) := by
      exact e₂ ▸ .root _ _
    simpa [numeral, spine, iterateApp] using
      (.tail (.tail (.refl _) h₁) h₂ : Multi
        (app (app (lam (lam (app (var 1) (spine 1 (var 0) n)))) f) a)
        (iterateApp f a (n+1)))

private theorem foldRun (n : Nat) :
    Multi (app (iterateApp predStep predBase n) (var 1))
      (spine 1 (var 0) n) := by
  induction n with
  | zero =>
    simpa [iterateApp, predBase, spine] using
      (.tail (.refl _) (Step.root _ _) : Multi
        (app predBase (var 1)) (var 0))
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
