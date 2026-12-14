import FrontierResearch.LayersObsBeta

/-! Observation at terms with no permitted contraction. Under the plain
assignment a record can occur there only at a literal abstraction. -/
namespace FrontierResearch.Layers
namespace Obs

variable {K n m : Nat} {A : Side K true} {B : Side K false}

def ordinary (A : Side K true) (B : Side K false) : Env A B := fun _ => Val.plain 1

theorem pushed (A : Side K true) (B : Side K false) :
    push (ordinary A B) (Val.plain 1) = ordinary A B := by
  funext i
  cases i <;> rfl

/-- Besides the size, retain the witnesses needed when this term
occurs in function position. -/
structure Readout (n m : Nat) (t : Timed) (v : Val A B) : Prop where
  size : v.size.val = min K (nodes t.erase)
  left : A.fires v.l = true → ∃ q u, t = .lam q u ∧ q.allowed n m
  right : B.fires v.r = true → ∃ q u, t = .lam q u ∧ q.allowed n m

theorem plain_readout (t : Timed) (i : Nat) (h : min K i = min K (nodes t.erase)) :
    Readout n m t (Val.plain (A := A) (B := B) i) where
  size := h
  left e := by have y := A.inert.symm.trans e; contradiction
  right e := by have y := B.inert.symm.trans e; contradiction

theorem readout (a : Laws A n 0) (b : Laws B m 0) (t : Timed) (h : Finished n m t) :
    Readout n m t (eval (ordinary A B) t) := by
  induction t with
  | var q i =>
    simp only [eval, ordinary, Val.plain, Val.bump, A.raiseBlank, B.raiseBlank]
    exact plain_readout _ 1 rfl
  | lam q t ih =>
    have g := ih (fun _ e => h _ (.lam e))
    rw [eval]
    constructor
    · change min K ((eval (push (ordinary A B) (Val.plain 1)) t).size.val + 1) =
        min K (nodes t.erase + 1)
      rw [pushed, g.size]
      omega
    · intro e
      exact ⟨q,t,rfl,.inl ((a.test q _ (Nat.zero_le _)).mp e)⟩
    · intro e
      exact ⟨q,t,rfl,.inr ((b.test q _ (Nat.zero_le _)).mp e)⟩
  | app d f u ih jh =>
    have g := ih (fun _ e => h _ (.left e))
    have j := jh (fun _ e => h _ (.right e))
    have no : ¬ ∃ q t, f = .lam q t ∧ q.allowed n m := by
      rintro ⟨q,t,rfl,e⟩
      exact h _ (.root e)
    have l : A.fires (eval (ordinary A B) f).l ≠ true := fun e => no (g.left e)
    have r : B.fires (eval (ordinary A B) f).r ≠ true := fun e => no (g.right e)
    rw [eval, Val.app, if_neg l, if_neg r]
    simp only [Val.bump, Val.plain, A.raiseBlank, B.raiseBlank]
    apply plain_readout
    rw [g.size, j.size, LT.erase, nodes]
    omega

theorem measure (a : Laws A n 0) (b : Laws B m 0) {t u : Timed}
    (h : Cofinal.Path (Fire n m) t u) (e : Finished n m u) :
    observe A B t = min K (nodes u.erase) := by
  change (eval (ordinary A B) t).size.val = _
  rw [sequence a b _ h]
  exact (readout a b _ e).size

end Obs

theorem observation : Observation := by
  intro K
  exact ⟨Obs.model K true, Obs.model K false, fun n m _ _ h e =>
    Obs.measure (Obs.laws K true n) (Obs.laws K false m) h e⟩

end FrontierResearch.Layers
