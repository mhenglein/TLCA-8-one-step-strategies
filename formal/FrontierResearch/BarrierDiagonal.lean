import FrontierResearch.BarrierCode

/-! Run the program choosing both unused arms on its own code.
Every strategy using one program for all vertices misses a meeting. -/
namespace FrontierResearch.Barrier
open Beta Tm Diagonal Enumeration Strategy Cofinal Eff Recursive

namespace DiagonalBarrier

open Graph Program

def flip (b : Bool) : Bool := !b

def branch (v : Vertex) : Bool := (v.2.2.getD (false,0)).1

def leftLocked (t : Tm) (b : Bool) (v : Vertex) : Prop :=
  v = origin false t ∨ ∃ k, v = arm false b t k

def rightLocked (t : Tm) (c : Bool) (v : Vertex) : Prop :=
  v = origin true t ∨ ∃ k, v = arm true c t k

theorem branchCode {σ : Type} {a : σ → Nat} {v : σ → Vertex}
    (hv : C a v) : C a (fun i => branch (v i)) := by
  have ho : C a (fun i => (v i).2.2) := C.snd (C.snd hv)
  have hp : C a (fun i => ((v i).2.2.getD (false,0))) :=
    ho.getD (C.const a (false,0))
  exact C.fst hp

theorem inverseCode : C (fun n : Nat => n)
    (fun n => TreeCode.inverse n) := by
  apply C.ofCode
  exact (C.input (fun n : Nat => n)).congr
    (fun n => (TreeCode.encode_inverse n).symm)

theorem originInverseCode (s : Bool) : C (fun n : Nat => n)
    (fun n => origin s (TreeCode.inverse n)) := by
  exact Program.originCode (C.const _ s) inverseCode

theorem originFCode {f : Vertex → Vertex} (hf : C code f) (s : Bool) :
    C (fun n : Nat => n)
      (fun n => f (origin s (TreeCode.inverse n))) := by
  exact (hf.reindex (fun n => origin s (TreeCode.inverse n))).rebase
    (originInverseCode s).num

theorem noSelectedLeft {t : Tm} {b c : Bool} {k l : Nat} {d : Bool}
    (hopp : hasTag t k (tag (flip b) (flip c)) = true)
    (h : hasTag t l (tag b d) = true) : False := by
  have e := BetaProbe.hasTag_unique h hopp
  cases b <;> cases c <;> cases d <;> simp [flip,tag] at e

theorem noSelectedRight {t : Tm} {b c : Bool} {k l : Nat} {d : Bool}
    (hopp : hasTag t k (tag (flip b) (flip c)) = true)
    (h : hasTag t l (tag d c) = true) : False := by
  have e := BetaProbe.hasTag_unique h hopp
  cases b <;> cases c <;> cases d <;> simp [flip,tag] at e

theorem left_lock_step {f : Vertex → Vertex} (leg : Legal f)
    {t : Tm} {b : Bool} (horigin : f (origin false t) = arm false b t 0)
    (hno : ∀ k d, ¬ hasTag t k (tag b d) = true)
    {v : Vertex} (hv : leftLocked t b v) : leftLocked t b (f v) := by
  rcases hv with rfl | ⟨k,rfl⟩
  · rw [horigin]
    exact Or.inr ⟨0,rfl⟩
  · rcases leg (arm false b t k) with ⟨he,_⟩ | he
    · simp [next,arm] at he
    · simp [Edge,next,arm,hno k false,hno k true] at he
      exact he.imp_right fun e => ⟨k+1,e⟩

theorem right_lock_step {f : Vertex → Vertex} (leg : Legal f)
    {t : Tm} {c : Bool} (horigin : f (origin true t) = arm true c t 0)
    (hno : ∀ k d, ¬ hasTag t k (tag d c) = true)
    {v : Vertex} (hv : rightLocked t c v) : rightLocked t c (f v) := by
  rcases hv with rfl | ⟨k,rfl⟩
  · rw [horigin]
    exact Or.inr ⟨0,rfl⟩
  · rcases leg (arm true c t k) with ⟨he,_⟩ | he
    · simp [next,arm] at he
    · simp [Edge,next,arm,hno k false,hno k true] at he
      exact he.imp_right fun e => ⟨k+1,e⟩

theorem left_locked_iterate {f : Vertex → Vertex} (leg : Legal f)
    {t : Tm} {b : Bool} (horigin : f (origin false t) = arm false b t 0)
    (hno : ∀ k d, ¬ hasTag t k (tag b d) = true) (n : Nat) :
    leftLocked t b (iterate f (origin false t) n) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [iterate,System.iterate]
    exact left_lock_step leg horigin hno ih

theorem right_locked_iterate {f : Vertex → Vertex} (leg : Legal f)
    {t : Tm} {c : Bool} (horigin : f (origin true t) = arm true c t 0)
    (hno : ∀ k d, ¬ hasTag t k (tag d c) = true) (n : Nat) :
    rightLocked t c (iterate f (origin true t) n) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [iterate,System.iterate]
    exact right_lock_step leg horigin hno ih

theorem disjoint_lanes {t : Tm} {b c : Bool} {x y : Vertex}
    (hx : leftLocked t b x) (hy : rightLocked t c y) : x ≠ y := by
  rcases hx with rfl | ⟨k,rfl⟩ <;> rcases hy with rfl | ⟨l,rfl⟩ <;>
    simp [origin,arm]

def opposite (f : Vertex → Vertex) (e : Nat) :=
  let t := TreeCode.inverse e
  tag (flip (branch (f (origin false t)))) (flip (branch (f (origin true t))))

theorem computes {f : Vertex → Vertex} (hf : C code f) : Unary (opposite f) :=
  C.asUnary (tagCode (branchCode (originFCode hf false)).not
    (branchCode (originFCode hf true)).not)

theorem picks {f : Vertex → Vertex} (leg : Legal f) (s : Bool) (t : Tm) :
    f (origin s t) = arm s (branch (f (origin s t))) t 0 := by
  have h := (leg (origin s t)).resolve_left fun e => neverNormal _ e.1
  simp [Edge] at h
  rcases h with e|e <;> rw [e] <;> rfl

theorem diagonal {f : Vertex → Vertex} (hf : C code f) :
    ∃ t k, hasTag t k (tag (flip (branch (f (origin false t))))
        (flip (branch (f (origin true t))))) = true := by
  obtain ⟨t,_,h⟩ := unaryProgram (computes hf)
  have run := h (TreeCode.encode t)
  simp only [opposite,TreeCode.inverse_encode] at run
  obtain ⟨k,m⟩ := BetaProbe.multi_desc run
  exact ⟨t,k,List.any_eq_true.mpr ⟨_,m,decide_eq_true rfl⟩⟩

theorem fails {f : Vertex → Vertex} (hf : C code f) (leg : Legal f) :
    ∃ t, Path Edge (origin false t) (origin true t) ∧
      ∀ i j, iterate f (origin false t) i ≠ iterate f (origin true t) j := by
  obtain ⟨t,k,h⟩ := diagonal hf
  refine ⟨t,(origin_arm_path _ _ _ _).trans
    (.cons (bridge_edge h) (.one (return_edge _ _ _ _))),fun i j => ?_⟩
  exact disjoint_lanes (left_locked_iterate leg (picks leg false t)
    (fun _ _ => noSelectedLeft h) i) (right_locked_iterate leg (picks leg true t)
    (fun _ _ => noSelectedRight h) j)

end DiagonalBarrier

theorem impossible : ¬ ∃ f, C code f ∧ Legal f ∧ CR f := by
  rintro ⟨f,h,l,m⟩
  obtain ⟨t,p,k⟩ := DiagonalBarrier.fails h l
  obtain ⟨i,j,eq⟩ := m _ _ (p.map fun _ _ e => .inl e)
  exact k i j eq

end FrontierResearch.Barrier
