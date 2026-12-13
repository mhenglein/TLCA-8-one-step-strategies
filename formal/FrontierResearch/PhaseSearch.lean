import FrontierResearch.PhaseWarning

/-! Equivalence of two *sufficient* hypotheses for Q005. Neither
negative answers nor a uniform search bound are assumed computable
on arbitrary convertible inputs with no periodicity promise. -/
namespace FrontierResearch.Phase
open Beta Strategy Cofinal Protect Tail Block
open Ray (Repeats stage develops)
variable {u v x y z : Tm} {k n : Nat}
open Eff

def Complete (r : Radius) :=
  ∀ x y k l, Period x k → Period y l → Same G x y →
    ∃ j, Short (r x y k l) x (stage y j)

def Exact (b : Warning) :=
  ∀ u v, Periodic u → Periodic v → b u v → ¬ Same G u v

theorem exactOf {r : Radius} (h : Complete r) : Exact (warns r) := by
  rintro u v _ _ ⟨k,l,p,q,w⟩ s
  obtain ⟨j,m⟩ := h u v k l p q s
  exact Bool.noConfusion (((succeeds q).mpr ⟨j,m.member⟩).symm.trans w)

variable {b : Warning} (d : Detector b) (h : Covers b)

/-- Invalid return times permit immediate success. Otherwise either
the negative detector fires or the beta ball reaches the exact endpoint. -/
def done (x y : Tm) (k l n : Nat) : Bool :=
  !(decide (stage x (k+1) = x) && decide (stage y (l+1) = y)) ||
    ((d.check x y).test n || decide (y ∈ ball G x n))

include h in
theorem halts (x y k l) : ∃ n, done d x y k l n = true := by
  by_cases a : Period x k ∧ Period y l
  · have p : Periodic x := ⟨k,a.1⟩
    have q : Periodic y := ⟨l,a.2⟩
    by_cases e : Same G x y
    · obtain ⟨n,r⟩ := inside (reaches G q.recurs e)
      exact ⟨n,by simp [done,r]⟩
    obtain ⟨n,c⟩ := (d.check _ _).full (h x y p q e)
    exact ⟨n,by simp [done,c n (Nat.le_refl n)]⟩
  refine ⟨0,?_⟩
  unfold Period at a
  have e : (decide (stage x (k+1) = x) && decide (stage y (l+1) = y)) = false :=
    Bool.eq_false_iff.mpr fun z => a (by simpa using z)
  simp [done,e]

def query (x y : Tm) (k l n : Nat) := Probe.check (done d x y k l n = true)

def limit (x y : Tm) (k l : Nat) :=
  (Probe.seek Covered.naturals (query d x y k l) (halts d h x y k l)).val

theorem computed : Computed (limit d h) := by
  intro δ a k l u v hu hv hk hl
  apply C.findSeek Covered.nums (fun i => query d (u i) (v i) (k i) (l i))
    (fun i => halts d h (u i) (v i) (k i) (l i))
  have x := (hu.carry Nat).carry Nat
  have y := (hv.carry Nat).carry Nat
  have m := (hk.carry Nat).carry Nat
  have j := (hl.carry Nat).carry Nat
  have n := C.arg (extra a Nat) Nat
  have t := ((returnsCode x m).and (returnsCode y j)).not.or
    ((d.code x y n).or (y.memL (ballCode G dev x n)))
  exact t.congr fun i => by simp [query,Probe.check,done]

theorem complete (e : Exact b) : Complete (limit d h) := by
  intro x y k l p q s
  have w : done d x y k l (limit d h x y k l) = true :=
    (Probe.seek Covered.naturals (query d x y k l) (halts d h x y k l)).property
  have no : (d.check x y).test (limit d h x y k l) = false :=
    Bool.eq_false_iff.mpr fun a => e x y ⟨k,p⟩ ⟨l,q⟩ ((d.check x y).sound _ a) s
  unfold Period at p q
  exact ⟨0,bounded (y := y) ⟨k,p⟩ ⟨l,q⟩ (by simpa [done,p,q,no] using w)⟩

theorem equivalence : (∃ b, Nonempty (Detector b) ∧ Covers b ∧ Exact b) ↔
    ∃ r, Computed r ∧ Complete r := by
  constructor
  · rintro ⟨_,⟨d⟩,c,g⟩
    exact ⟨_,computed d c,complete d c g⟩
  rintro ⟨r,a,c⟩
  exact ⟨_,⟨detector a⟩,covers r,exactOf c⟩

theorem sufficient {r : Radius} (c : Computed r) (f : Complete r) : ProtectBeta.Goal :=
  Block.sufficient (detector c) (covers r) (exactOf f)

end FrontierResearch.Phase
