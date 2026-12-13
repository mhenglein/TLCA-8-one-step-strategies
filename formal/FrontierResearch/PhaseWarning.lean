import FrontierResearch.PhaseDistance

/-! Search from the first point to any phase of the second.
Supply both return times. The bound must be total even when
the proposed return times are invalid. -/
namespace FrontierResearch.Phase
open Beta Strategy Cofinal Protect Tail Block
open Ray (Repeats stage develops)
variable {u v x y z : Tm} {k n : Nat}
open Eff

abbrev Radius := Tm → Tm → Nat → Nat → Nat

def Computed (r : Radius) :=
  ∀ {δ : Type} {a k l : δ → Nat} {u v : δ → Tm},
    C a u → C a v → C a k → C a l → C a (fun i => r (u i) (v i) (k i) (l i))

theorem numerical {r : Radius} : Computed r ↔
    C (code (α := (Tm × Tm) × (Nat × Nat)))
      (fun z => r z.1.1 z.1.2 z.2.1 z.2.2) := by
  constructor
  · intro g
    have a := C.id ((Tm × Tm) × (Nat × Nat))
    exact g a.fst.fst a.fst.snd a.snd.fst a.snd.snd
  intro g δ a k l u v hu hv hk hl
  exact (g.reindex fun i => ((u i,v i),(k i,l i))).rebase ((hu.pair hv).pair (hk.pair hl)).num

def meets (u v : Tm) (l n : Nat) :=
  (List.range (l+1)).any fun j => decide (stage v j ∈ wave u n)

theorem succeeds {l : Nat} (p : Period v l) :
    meets u v l n = true ↔ ∃ j, stage v j ∈ wave u n := by
  simp only [meets,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨j,_,h⟩; exact ⟨_,h⟩
  rintro ⟨i,h⟩
  obtain ⟨j,m,e⟩ := hit p i
  exact ⟨j,m,e ▸ h⟩

def warns (r : Radius) (u v : Tm) :=
  ∃ k l, Period u k ∧ Period v l ∧ meets u v l (r u v k l) = false

theorem covers (r) : Covers (warns r) := by
  rintro u v ⟨k,p⟩ ⟨l,q⟩ h
  refine ⟨k,l,p,q,Bool.eq_false_iff.mpr ?_⟩
  intro m
  obtain ⟨j,g⟩ := (succeeds q).mp m
  exact h ⟨_,below g,develops _ j⟩

def test (r : Radius) (u v : Tm) : Probe (warns r u v) :=
  let atPair (k l) := Period u k ∧ Period v l ∧ meets u v l (r u v k l) = false
  Probe.someOf (p := fun k => ∃ l, atPair k l) Covered.naturals fun k =>
    Probe.someOf (p := atPair k) Covered.naturals fun l =>
      (Probe.check (stage u (k+1) = u)).both
        ((Probe.check (stage v (l+1) = v)).both (Probe.check (meets u v l (r u v k l) = false)))

variable {δ : Type} {a h j m : δ → Nat} {s t : δ → Tm} {r : Radius}

theorem returnsCode (hs : C a s) (hh : C a h) :
    C a (fun i => decide (stage (s i) (h i+1) = s i)) :=
  (C.orbit syntaxOps.star hs hh.succ).eq hs

theorem meetsCode (hs : C a s) (ht : C a t) (hj : C a j) (hm : C a m) :
    C a (fun i => meets (s i) (t i) (j i) (m i)) := by
  apply hj.succ.range.any (g := fun i k => decide (stage (t i) k ∈ wave (s i) (m i)))
  exact (C.orbit syntaxOps.star (ht.carry Nat) (C.arg _ Nat)).memL ((waveCode hs hm).carry _)

theorem testCode (c : Computed r) (hs : C a s) (ht : C a t) (hm : C a m) :
    C a (fun i => (test r (s i) (t i)).test (m i)) := by
  let atPair (i : δ) (k l : Nat) :=
    decide (stage (s i) (k+1) = s i) && (decide (stage (t i) (l+1) = t i) &&
      decide (meets (s i) (t i) l (r (s i) (t i) k l) = false))
  apply (Covered.nums hm).any (g := fun i k =>
    (Covered.naturals.atDepth (m i)).any (atPair i k))
  apply (Covered.nums (hm.carry Nat)).any (g := fun i => atPair i.1 i.2)
  have x := (hs.carry Nat).carry Nat
  have y := (ht.carry Nat).carry Nat
  have k := (C.arg a Nat).carry Nat
  have l := C.arg (extra a Nat) Nat
  exact (returnsCode x k).and ((returnsCode y l).and
    ((meetsCode x y l (c x y k l)).not.congr fun i => by simp))

def detector (c : Computed r) : Detector (warns r) := ⟨test r,testCode c⟩

end FrontierResearch.Phase
