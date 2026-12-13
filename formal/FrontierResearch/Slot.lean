import FrontierResearch.Closed
import FrontierResearch.DirectedBeta

/-! A reusable open slot in an untyped beta term.

`Frame t k x` says that `x`, viewed under `k` binders, is built from bound
variables and occurrences of `var k` applied to closed reducts of `t`.  The
slot variable is therefore free at the current depth.  The small lemma below
is the intended reduction invariant: beta reduction can duplicate or erase
slots, but every surviving slot still carries a reduct of the same `t`.
-/
namespace FrontierResearch.Slot

open Beta Tm Diagonal DirectedBeta Enumeration Cofinal

inductive Frame (t : Tm) : Nat → Tm → Prop
  | var {k i} : i < k → Frame t k (.var i)
  | lam {k b} : Frame t (k+1) b → Frame t k (.lam b)
  | app {k f a} : Frame t k f → Frame t k a → Frame t k (.app f a)
  | marker {k a} : Closed a → Multi t a → Frame t k (.app (.var k) a)

theorem Frame.ofClosed {t u : Tm} {k : Nat} (h : ClosedAt k u) : Frame t k u := by
  induction u generalizing k with
  | var i => exact .var h
  | lam b ih => exact .lam (ih h)
  | app f a ih jh => exact .app (ih h.1) (jh h.2)

private theorem renClosed {a : Tm} (h : Closed a) (r : Nat → Nat) : ren r a = a := by
  rw [← sid (ren r a), sr]
  exact substClosed h _ (by intros; omega)

private theorem underBound {k l : Nat} {r : Nat → Nat}
    (h : ∀ i, i < k → r i < l) :
    ∀ i, i < k+1 → under r i < l+1 := by
  intro i hi
  cases i with
  | zero => simp [under]
  | succ i =>
    simp only [under]
    exact Nat.succ_lt_succ (h i (by omega))

theorem Frame.rename {t u : Tm} {k l : Nat} (h : Frame t k u) (r : Nat → Nat)
    (bound : ∀ i, i < k → r i < l) (slot : r k = l) :
    Frame t l (ren r u) := by
  induction h generalizing l r with
  | var h => exact .var (bound _ h)
  | lam h ih =>
    apply Frame.lam
    apply ih (l := l+1) (r := under r)
    · exact underBound bound
    · simp only [under]
      rw [slot]
  | app hf ha ih jh => exact .app (ih r bound slot) (jh r bound slot)
  | marker c m =>
    simp only [ren]
    rw [renClosed c r, slot]
    exact .marker c m

theorem Frame.shift {t u : Tm} {k : Nat} (h : Frame t k u) :
    Frame t (k+1) (ren Nat.succ u) := by
  apply h.rename Nat.succ
  · intro i hi
    omega
  · rfl

theorem Frame.subst {t u : Tm} {k l : Nat} (h : Frame t k u)
    {σ : Nat → Tm} (args : ∀ i, i < k → Frame t l (σ i))
    (slot : σ k = Tm.var l) : Frame t l (Tm.subst σ u) := by
  induction h generalizing l σ with
  | var h => exact args _ h
  | lam h ih =>
    apply Frame.lam
    apply ih (l := l+1) (σ := up σ)
    · intro i hi
      cases i with
      | zero => exact .var (by omega)
      | succ i =>
        simpa only [up, shift_eq] using
          (args i (by omega)).rename Nat.succ (by omega) rfl
    · rw [up, slot, shift_eq]
      rfl
  | app hf ha ih jh =>
    exact .app (ih (l := l) (σ := σ) args slot)
      (jh (l := l) (σ := σ) args slot)
  | marker c m =>
    change Frame t l (Tm.app (σ _) (Tm.subst σ _))
    rw [slot, substClosed c σ (by intros; omega)]
    exact .marker c m

theorem Frame.replace {t b a : Tm} {k : Nat} (h : Frame t (k+1) b)
    (ha : Frame t k a) : Frame t k (beta b a) := by
  apply h.subst (σ := betaSub a)
  · intro i hi
    cases i with
    | zero => simpa [betaSub] using ha
    | succ i => exact .var (by omega)
  · simp [betaSub]

private theorem Frame.notVar {t : Tm} {k : Nat} : ¬ Frame t k (.var k) := by
  intro h
  cases h with
  | var h => omega

inductive HasMarker : Nat → Tm → Tm → Prop
  | root {k a} : HasMarker k (.app (.var k) a) a
  | appLeft {k f a b} : HasMarker k f a → HasMarker k (.app f b) a
  | appRight {k f a b} : HasMarker k a b → HasMarker k (.app f a) b
  | lam {k u a} : HasMarker (k+1) u a → HasMarker k (.lam u) a

private theorem weakenTo {a : Tm} (c : Closed a) : ∀ k, ClosedAt k a := by
  intro k
  induction k with
  | zero => exact c
  | succ k ih => exact Diagonal.weaken ih

theorem HasMarker.notClosed {x a : Tm} {k : Nat} (m : HasMarker k x a) :
    ¬ ClosedAt k x := by
  induction m with
  | root =>
    intro c
    simp only [ClosedAt] at c
    exact (Nat.lt_irrefl _ c.1).elim
  | appLeft m ih => intro c; exact ih c.1
  | appRight m ih => intro c; exact ih c.2
  | lam m ih => intro c; exact ih c

theorem Frame.carries {t x a : Tm} {k : Nat} (h : Frame t k x)
    (m : HasMarker k x a) : Closed a ∧ Multi t a := by
  induction h with
  | var h => cases m
  | lam h ih =>
    cases m with
    | lam m => exact ih m
  | app hf ha ihf iha =>
    cases m with
    | root => exact (Frame.notVar hf).elim
    | appLeft m => exact ihf m
    | appRight m => exact iha m
  | @marker k a c d =>
    cases m with
    | root => exact ⟨c,d⟩
    | appLeft m => cases m
    | appRight m => exact (m.notClosed (weakenTo c k)).elim

theorem Frame.existsMarker {t x : Tm} {k : Nat} (h : Frame t k x)
    (n : ¬ ClosedAt k x) : ∃ a, HasMarker k x a := by
  induction h with
  | @var k i h => exact (n h).elim
  | @lam k b h ih =>
    by_cases c : ClosedAt (k+1) b
    · exact (n c).elim
    · obtain ⟨a,m⟩ := ih c
      exact ⟨a,.lam m⟩
  | @app k f a hf ha ihf iha =>
    by_cases c : ClosedAt k f
    · by_cases d : ClosedAt k a
      · exact (n ⟨c,d⟩).elim
      · obtain ⟨a,m⟩ := iha d
        exact ⟨a,.appRight m⟩
    · obtain ⟨a,m⟩ := ihf c
      exact ⟨a,.appLeft m⟩
  | @marker k a c d => exact ⟨_,.root⟩

theorem Frame.step {t x y : Tm} {k : Nat} (h : Frame t k x) (e : Step x y) :
    Frame t k y := by
  induction h generalizing y with
  | var h => cases e
  | lam h ih =>
    cases e with
    | lam e => exact .lam (ih e)
  | app hf ha ihf iha =>
    cases e with
    | appLeft e => exact .app (ihf e) ha
    | appRight e => exact .app hf (iha e)
    | root b a =>
      cases hf with
      | lam h => exact h.replace ha
  | marker c d =>
    cases e with
    | appLeft e => cases e
    | appRight e => exact .marker (ClosedVariants.scopeStep e c) (.tail d e)

theorem Frame.multi {t x y : Tm} {k : Nat} (h : Frame t k x) (p : Multi x y) :
    Frame t k y := by
  induction p with
  | refl => exact h
  | tail _ e ih => exact Frame.step ih e

private theorem closedMulti {x y : Tm} (p : Multi x y) :
    Closed x → Closed y := by
  induction p with
  | refl => exact id
  | tail _ e ih => exact fun h => ClosedVariants.scopeStep e (ih h)

private theorem nonclosedReduct {x y : Tm} (r : RecurrentTerm x)
    (p : Multi x y) (n : ¬ Closed x) : ¬ Closed y := by
  intro c
  exact n (closedMulti (r y p) c)

theorem reflect {t u x y : Tm} (hx : Frame t 0 x) (hy : Frame u 0 y)
    (rx : RecurrentTerm x) (nx : ¬ Closed x) (p : Converts x y) :
    Converts t u := by
  obtain ⟨z,xz,yz⟩ := joined p
  have nz : ¬ Closed z := nonclosedReduct rx xz nx
  have hxz : Frame t 0 z := hx.multi xz
  have hyz : Frame u 0 z := hy.multi yz
  obtain ⟨a,m⟩ := hxz.existsMarker nz
  have hm₁ := hxz.carries m
  have hm₂ := hyz.carries m
  exact (converted hm₁.2).trans (graph.reverse (converted hm₂.2))

end FrontierResearch.Slot
