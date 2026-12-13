import FrontierResearch.RotorMap

/-! Compare two periodic inputs at a common period and under
the same number of binders. The finite program also returns on
false period claims and on arbitrary terms. -/
namespace FrontierResearch.Rotor
open Beta Tm Strategy Cofinal Proper Diagonal Eff Protect Tail Block
open Ray (stage)

def Static (x : Tm) := Closed x ∧ star x = x

abbrev Test := Tm × Tm → Bool

def Correct (t : Test) :=
  ∀ x y, Static x → Static y → (t (x,y) = true ↔ Converts x y)

def Comparison := ∃ t : Test, C code t ∧ Correct t

theorem join {x y} : Same G x y ↔ Converts x y := by
  constructor
  · rintro ⟨z,r,s⟩
    exact joinConversion ⟨z,ofPath r,ofPath s⟩
  intro e
  obtain ⟨z,r,s⟩ := Enumeration.joined e
  exact ⟨z,toPath r,toPath s⟩

theorem ofRadius {r} (c : Phase.Computed r) (h : Phase.Complete r) : Comparison := by
  let t : Test := fun z => Phase.meets z.1 z.2 0 (r z.1 z.2 0 0)
  refine ⟨t,?_,?_⟩
  · have a := C.id (Tm × Tm)
    have z := C.const (code (α := Tm × Tm)) (0 : Nat)
    exact Phase.meetsCode a.fst a.snd z (c a.fst a.snd z z)
  intro x y p q
  have a : Period x 0 := p.2
  have b : Period y 0 := q.2
  rw [← join]
  constructor
  · intro e
    obtain ⟨j,m⟩ := (Phase.succeeds b).mp e
    exact ⟨_,Phase.below m,Ray.develops _ j⟩
  intro e
  obtain ⟨j,m⟩ := h x y 0 0 a b e
  exact (Phase.succeeds b).mpr ⟨j,m.member⟩

def common (k l : Nat) := ((k+1)*(l+1)).pred

theorem synchronize {x y k l} (p : Period x k) (q : Period y l) :
    Period x (common k l) ∧ Period y (common k l) := by
  have e : common k l + 1 = (k+1)*(l+1) :=
    Nat.succ_pred_eq_of_pos (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
  unfold Period
  rw [e,Phase.back q,Nat.mul_comm,Phase.back p]
  exact ⟨rfl,rfl⟩

def wrapAll (x : Tm) (n p : Nat) := lam (pack (closeN x n) p)

def compareAt (t : Test) (x y : Tm) (k l : Nat) :=
  let n := need x + need y
  let p := common k l
  t (wrapAll x n p,wrapAll y n p)

theorem compareCode {t : Test} (c : C code t) {δ : Type} {a k l : δ → Nat} {u v : δ → Tm}
    (x : C a u) (y : C a v) (j : C a k) (m : C a l) :
    C a (fun i => compareAt t (u i) (v i) (k i) (l i)) := by
  have n := (needCode.eval x).add (needCode.eval y)
  have p := (product j.succ m.succ).pred
  exact c.eval ((packCode (closeCode x n) p).tmLam.pair (packCode (closeCode y n) p).tmLam)

def warns (t : Test) (x y : Tm) :=
  ∃ k l, Period x k ∧ Period y l ∧ compareAt t x y k l = false

def probe (t : Test) (x y : Tm) : Probe (warns t x y) :=
  let f (k l) := Period x k ∧ Period y l ∧ compareAt t x y k l = false
  Probe.someOf (p := fun k => ∃ l, f k l) Covered.naturals fun k =>
    Probe.someOf (p := f k) Covered.naturals fun l =>
      (Probe.check (stage x (k+1) = x)).both
        ((Probe.check (stage y (l+1) = y)).both (Probe.check (compareAt t x y k l = false)))

def detector {t : Test} (c : C code t) : Detector (warns t) := by
  refine ⟨probe t,?_⟩
  intro δ a n u v hu hv hn
  let f (i : δ) (k l : Nat) :=
    decide (stage (u i) (k+1) = u i) && (decide (stage (v i) (l+1) = v i) &&
      decide (compareAt t (u i) (v i) k l = false))
  apply (Covered.nums hn).any (g := fun i k =>
    (Covered.naturals.atDepth (n i)).any (f i k))
  apply (Covered.nums (hn.carry Nat)).any (g := fun i => f i.1 i.2)
  have x := (hu.carry Nat).carry Nat
  have y := (hv.carry Nat).carry Nat
  have k := (C.arg a Nat).carry Nat
  have l := C.arg (extra a Nat) Nat
  exact (Phase.returnsCode x k).and ((Phase.returnsCode y l).and
    ((compareCode c x y k l).not.congr fun i => by simp))

end FrontierResearch.Rotor
