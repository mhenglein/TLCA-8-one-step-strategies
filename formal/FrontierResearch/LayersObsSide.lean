import FrontierResearch.LayersEval

/-! Single-side semantics with a finite number of time levels.
At each new level a record stores a function on the preceding level.
A successor mark forces its argument and result back into that level.
The construction works for arbitrary natural budgets. -/
namespace FrontierResearch.Layers.Obs

variable {K H t : Nat} {c : Bool}

abbrev Pair (K : Nat) (D : Type) := Amt K × D
abbrev Table (K : Nat) (D : Type) := Pair K D → Pair K D

def change {D E : Type} (f : D → E) (v : Pair K D) : Pair K E := (v.1, f v.2)

/-- The firing and application equations are needed only on times
from t through H-1. Raising is defined for every mark. -/
structure Laws (A : Side K c) (H t : Nat) : Prop where
  twice : ∀ d q v, A.raise d (A.raise q v) = A.raise (d.mix q) v
  liftAbs : ∀ d q F, A.raise d (A.abs q F) = A.abs (d.mix q) F
  blocked : ∀ (d : Mark) v, d.budget c = 0 → A.raise d v = A.blank
  noAbs : ∀ (q : Mark) F, q.budget c = 0 → A.abs q F = A.blank
  test : ∀ (q : Mark) F, t ≤ q.time →
    (A.fires (A.abs q F) = true ↔ q.active c ∧ q.time < H)
  applyAbs : ∀ (q : Mark) F v, t ≤ q.time → q.time < H → q.active c →
    A.call (A.abs q F) v =
      change (A.raise q.next) (F (change (A.raise q.next) v))

theorem assoc (p q r : Mark) : p.mix (q.mix r) = (p.mix q).mix r := by
  simp [Mark.mix, Nat.min_assoc, Nat.max_assoc]

theorem bud (p q : Mark) (c) :
    (p.mix q).budget c = min (p.budget c) (q.budget c) := by
  cases c <;> rfl

def stop (K : Nat) (c : Bool) : Side K c where
  D := Unit
  blank := ()
  raise _ _ := ()
  abs _ _ := ()
  fires _ := false
  call _ v := v
  raiseBlank _ := rfl
  inert := rfl
  active _ _ h := by contradiction

theorem stop_laws (K : Nat) (c : Bool) (t : Nat) : Laws (stop K c) t t where
  twice _ _ _ := rfl
  liftAbs _ _ _ := rfl
  blocked _ _ _ := rfl
  noAbs _ _ _ := rfl
  test q _ b := by simp [stop, Nat.not_lt.mpr b]
  applyAbs _ _ _ b e _ := (Nat.not_lt.mpr b e).elim

namespace Level

variable (A : Side K c)

/-- The left summand is the old level. The right summand stores a
mark and a function on old values. Only the number of levels is finite,
since the two budgets in a mark may be arbitrary naturals. -/
abbrev D := A.D ⊕ (Mark × Table K A.D)

/-- Forget the added level by interpreting its record as an old abstraction.
After raising beyond the new time this loses no information (`lift_down`). -/
def down : D A → A.D
  | .inl v => v
  | .inr (q, F) => A.abs q F

def project (F : Table K (D A)) : Table K A.D :=
  fun v => change (down A) (F (change Sum.inl v))

def mk (t : Nat) (q : Mark) (F : Table K A.D) : D A :=
  if t < q.time ∨ q.budget c = 0 then .inl (A.abs q F) else .inr (q, F)

def lift (t : Nat) (d : Mark) : D A → D A
  | .inl v => .inl (A.raise d v)
  | .inr (q, F) => mk A t (d.mix q) F

def test : D A → Bool
  | .inl v => A.fires v
  | .inr (q, _) => decide (0 < q.budget c ∧ q.budget (!c) = 0)

def call : D A → Table K (D A)
  | .inl f => fun v =>
      change Sum.inl (A.call f (change (down A) v))
  | .inr (q, F) => fun v =>
      change Sum.inl (change (A.raise q.next)
        (F (change (A.raise q.next) (change (down A) v))))

def extend (t : Nat) : Side K c where
  D := D A
  blank := .inl A.blank
  raise := lift A t
  abs q F := mk A t q (project A F)
  fires := test A
  call := call A
  raiseBlank q := congrArg Sum.inl (A.raiseBlank q)
  inert := A.inert
  active q F h := by
    change test A (mk A t q (project A F)) = true at h
    unfold mk at h
    split at h
    · exact A.active _ _ h
    · unfold Mark.active
      exact of_decide_eq_true h

variable {A}
theorem lift_mk (a : Laws A H (t+1)) (d q : Mark) (F : Table K A.D) :
    lift A t d (mk A t q F) = mk A t (d.mix q) F := by
  by_cases h : t < q.time ∨ q.budget c = 0
  · have h' : t < (d.mix q).time ∨ (d.mix q).budget c = 0 := by
      rw [bud]
      show t < max d.time q.time ∨ _
      omega
    simp only [mk, if_pos h, if_pos h', lift, a.liftAbs]
  · rw [mk, if_neg h]
    rfl

theorem lift_down (a : Laws A H (t+1)) (d : Mark) (b : t < d.time)
    (v : D A) : lift A t d v = .inl (A.raise d (down A v)) := by
  cases v with
  | inl => rfl
  | inr p =>
    obtain ⟨q,F⟩ := p
    have h : t < (d.mix q).time := Nat.lt_of_lt_of_le b (Nat.le_max_left _ _)
    simp only [lift, mk, if_pos (Or.inl h), down, a.liftAbs]

theorem paired (a : Laws A H (t+1)) (d : Mark) (b : t < d.time)
    (v : Pair K (D A)) :
    change (lift A t d) v =
      change (Sum.inl (β := Mark × Table K A.D)) (change (A.raise d) (change (down A) v)) := by
  simp only [change, lift_down a d b]

theorem call_mk (a : Laws A H (t+1)) (q : Mark) (F : Table K (D A))
    (v : Pair K (D A)) (b : t ≤ q.time) (e : q.time < H) (f : q.active c) :
    call A (mk A t q (project A F)) v =
      change (lift A t q.next) (F (change (lift A t q.next) v)) := by
  have h : t < q.next.time := Nat.lt_succ_of_le b
  rw [paired a _ h, paired a _ h]
  unfold mk
  split
  · rename_i l
    have l' : t < q.time := l.resolve_right (Nat.ne_of_gt f.1)
    simp only [call, a.applyAbs q _ _ l' e f, project]
  · rfl

theorem extend_laws (a : Laws A H (t+1)) (b : t < H) :
    Laws (extend A t) H t where
  twice d q v := by
    change lift A t d (lift A t q v) = lift A t (d.mix q) v
    cases v with
    | inl r => exact congrArg Sum.inl (a.twice d q r)
    | inr p =>
      obtain ⟨u,F⟩ := p
      rw [lift, lift_mk a, assoc, lift]
  liftAbs d q F := lift_mk a d q (project A F)
  blocked d v h := by
    change lift A t d v = .inl A.blank
    cases v with
    | inl r => exact congrArg Sum.inl (a.blocked d r h)
    | inr p =>
      obtain ⟨q,F⟩ := p
      have h' : (d.mix q).budget c = 0 := by rw [bud,h]; exact Nat.zero_min _
      simp only [lift, mk, if_pos (Or.inr h'), a.noAbs _ _ h']
  noAbs q F h := by
    change mk A t q (project A F) = .inl A.blank
    simp only [mk, if_pos (Or.inr h), a.noAbs _ _ h]
  test q F l := by
    change test A (mk A t q (project A F)) = true ↔ _
    unfold mk
    split
    · rename_i h
      rcases h with h|h
      · exact a.test _ _ h
      · rw [test, a.noAbs _ _ h, A.inert]
        simp [Mark.active, h]
    · rename_i h
      have ht : q.time < H := by omega
      simp [test, Mark.active, ht]
  applyAbs q F v l e f := call_mk a q F v l e f

end Level

/-- At depth zero all records are blank. Each further layer permits
one earlier time. -/
def build (K : Nat) (c : Bool) (t : Nat) :
    (d : Nat) → {A : Side K c // Laws A (t + d) t}
  | 0 => ⟨stop K c, stop_laws K c t⟩
  | d+1 =>
    let a := build K c (t+1) d
    ⟨Level.extend a.1 t, Level.extend_laws
        (show Laws a.1 (t + (d+1)) (t+1) by
          rw [show t + (d+1) = t+1+d by omega]
          exact a.2)
        (by omega)⟩

def model (K : Nat) (c : Bool) (H : Nat) : Side K c :=
  (build K c 0 H).1

theorem laws (K : Nat) (c : Bool) (H : Nat) : Laws (model K c H) H 0 := by
  unfold model
  simpa only [Nat.zero_add] using (build K c 0 H).2

end FrontierResearch.Layers.Obs
