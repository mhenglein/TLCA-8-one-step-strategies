import FrontierResearch.BarrierDiagonal
import FrontierResearch.StrictProgram

/-! The graph on the whole of Nat. Invalid vertex codes get a self-loop.
This tests exactly the numerical hypotheses used by the scheduler. -/
namespace FrontierResearch.Barrier.Numeric
open Cofinal Eff

def readBit (n : Nat) := decide (n = 1)

def decode (n : Nat) : Vertex :=
  let a := TreeCode.splitPair n
  let b := TreeCode.splitPair a.2
  let c := TreeCode.splitPair b.2.pred
  (readBit a.1, TreeCode.inverse b.1,
   if b.2 = 0 then none else some (readBit c.1,c.2))

theorem readCode (x : Vertex) : decode (code x) = x := by
  have pair {α β : Type} [Numbered α] [Numbered β] (a : α) (b : β) :
      code (a,b) = TreeCode.pair (code a) (code b) := rfl
  have bit (s : Bool) : readBit (code s) = s := by cases s <;> rfl
  rcases x with ⟨s,t,_|⟨b,k⟩⟩
  · simp only [decode,pair,TreeCode.split_pair,bit]
    rw [show code t = TreeCode.encode t from rfl,TreeCode.inverse_encode]
    rfl
  · simp only [decode,pair,TreeCode.split_pair,bit]
    rw [show code t = TreeCode.encode t from rfl,TreeCode.inverse_encode,
      show code (some (b,k)) = code (b,k)+1 from rfl,pair]
    simp only [Nat.succ_ne_zero,if_false,Nat.pred_succ,TreeCode.split_pair,bit]
    rfl

theorem decoding : C code decode := by
  have i := C.id Nat
  have k := i.unpairR.unpairR
  have p := (k.pred.unpairL.eq (C.const _ 1)).pair k.pred.unpairR
  exact (i.unpairL.eq (C.const _ 1)).pair
    ((DiagonalBarrier.inverseCode.eval i.unpairR.unpairL).pair
     (((k.eq (C.const _ 0)).cond (C.const _ none) p.some).congr fun x => by simp [readBit]))

def outgoing (n : Nat) : List Nat :=
  if code (decode n) = n then (next (decode n)).map code else [n]

theorem effective : C code outgoing := by
  have i := C.id Nat
  have l := (Program.nextCode.eval decoding).map (g := fun _ => code) (C.arg code Vertex).num
  exact ((decoding.num.eq i).cond l (i.cons (C.const _ []))).congr fun n => by simp [outgoing]

theorem coded (x : Vertex) : outgoing (code x) = (next x).map code := by
  simp [outgoing,readCode]

abbrev Moves (n m : Nat) := m ∈ outgoing n

theorem liftPath {x y} (p : Path Edge x y) : Path Moves (code x) (code y) := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih =>
    apply Path.cons _ ih
    rw [Moves,coded]
    exact List.mem_map.mpr ⟨_,h,rfl⟩

theorem back {n m} (h : Moves n m) : Path Moves m n := by
  unfold Moves outgoing at h
  split at h
  · rename_i e
    obtain ⟨u,k,rfl⟩ := List.mem_map.mp h
    exact e ▸ liftPath (Graph.back_edge k)
  · obtain rfl := List.mem_singleton.mp h
    exact .nil _

def system : System Nat where
  next := outgoing
  dev := id
  develops x := .nil x
  project _ _ _ h p := h.elim (fun e => (back e).trans p) (fun e => e.symm ▸ p)

theorem development : Development system := ⟨effective,C.id Nat⟩

theorem recurrent (x y) (p : system.Red x y) : system.Red y x := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih => exact ih.trans (back h)

theorem impossible : ¬ ∃ f, Rewriting.Total f ∧ StrictSchedule.Directed system f := by
  rintro ⟨f,⟨F,hF,cf⟩,l,m⟩
  let g := fun x : Vertex => decode (f (code x))
  have eff : C code g := decoding.eval (((C.input code).unary hF).congr
    fun x : Vertex => cf (code x))
  have step (x : Vertex) : Edge x (g x) ∧ code (g x) = f (code x) := by
    have h : outgoing (code x) = [] ∧ f (code x) = code x ∨ f (code x) ∈ outgoing (code x) :=
      l (code x)
    rw [coded] at h
    have e := h.resolve_left (fun t => neverNormal x (List.map_eq_nil_iff.mp t.1))
    obtain ⟨u,k,q⟩ := List.mem_map.mp e
    have a : g x = u := by unfold g; rw [← q,readCode]
    rw [a]
    exact ⟨k,q⟩
  have it (x : Vertex) (i : Nat) :
      System.iterate f (code x) i = code (iterate g x i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate,System.iterate,System.iterate,ih]
      exact (step _).2.symm
  obtain ⟨t,p,k⟩ := DiagonalBarrier.fails eff fun x => .inr (step x).1
  obtain ⟨i,j,e⟩ := m _ _ ⟨_,liftPath p,.nil _⟩
  exact k i j (Numbered.inj (((it _ _).symm.trans e).trans (it _ _)))

/-- One graph satisfies all the cofinal program hypotheses. Every vertex
is recurrent and there is no total recursive directed meeting strategy. -/
theorem counterexample : ∃ s : System Nat, Development s ∧
    (∀ x y, s.Red x y → s.Red y x) ∧
    (∃ f, Rewriting.Total f ∧ (∀ x, (s.next x = [] ∧ f x = x) ∨ s.Edge x (f x)) ∧
      ∀ x y, s.Red x y → ∃ n, s.Red y (System.iterate f x n)) ∧
    ¬ ∃ f, Rewriting.Total f ∧ StrictSchedule.Directed s f :=
  ⟨system,development,recurrent,
    Rewriting.cofinal system Covered.naturals (fun n => ⟨n,rfl⟩) development Covered.nums,
    impossible⟩

end FrontierResearch.Barrier.Numeric
