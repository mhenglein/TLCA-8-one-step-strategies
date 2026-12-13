import FrontierResearch.ListCode

/-! Course-of-values recursion on a surjective numbering. The program
builds the list of all prior values, with the original parameters fixed.
The recursive callback may be used under a guarded branch. -/
namespace FrontierResearch.Eff
open Beta

variable {σ α β : Type} [Numbered α] [Numbered β] {a : σ → Nat}

def Earlier (a : σ → Nat) (x : σ → α) (F : σ → α → β) :=
  ∀ {δ : Type} {b : δ → Nat} (r : δ → σ) {y : δ → α},
    C b (fun i => a (r i)) → C b y → (∀ i, code (y i) < code (x (r i))) →
    C b (fun i => F (r i) (y i))

theorem C.below {d : Nat → α} (eq : ∀ n, code (d n) = n) (F : σ → α → β)
    (step : ∀ {δ : Type} {b : δ → Nat} (k : δ → σ) {t : δ → α},
      C b (fun i => a (k i)) → C b t → Earlier b t (fun i => F (k i)) →
      C b (fun i => F (k i) (t i))) {x : σ → α} (hx : C a x) :
    C a (fun i => F i (x i)) := by
  let T (i : σ) (n : Nat) := (List.range n).map fun j => F i (d j)
  have entry (i : σ) (n : Nat) (y : α) (h : code y < n) :
      (T i n)[code y]? = Option.some (F i y) := by
    have e : d (code y) = y := Numbered.inj (eq _)
    rw [List.getElem?_eq_getElem (by simp [T,h])]
    simp [T,e]
  have aux {m : σ → Nat} (hm : C a m) : C a (fun i => T i (m i)) := by
    refine C.iter T (C.const _ []) ?_ hm
    let A (z : σ × Nat) := TreeCode.pair (a z.1) (TreeCode.pair z.2 (code (T z.1 z.2)))
    have l : C A (fun z => T z.1 z.2) := C.ofCode _ (C.right.rebase C.right)
    have n : C A (fun z => z.2) := C.left.rebase C.right
    have t : C A (fun z => d z.2) := C.ofCode _ (n.congr fun _ => (eq _).symm)
    have e : Earlier A (fun z => d z.2) (fun z => F z.1) := by
      intro δ b r y h hy le
      apply ((l.onArgs (r := r) h).item hy.num).fromSome
      intro i
      apply entry
      simpa only [eq] using le i
    have v := step Prod.fst C.left t e
    exact (l.append (v.cons (C.const _ []))).congr fun z => by simp [T,List.range_succ]
  exact ((aux hx.num.succ).item hx.num).fromSome fun _ => entry _ _ _ (Nat.lt_succ_self _)

def readPair (n : Nat) : Tm × Nat :=
  (TreeCode.inverse (TreeCode.splitPair n).1,(TreeCode.splitPair n).2)

theorem pairOnto (n : Nat) : code (readPair n) = n := by
  obtain ⟨i,j,h⟩ := TreeCode.pairOnto n
  rw [← h,readPair,TreeCode.split_pair]
  change TreeCode.pair (TreeCode.encode (TreeCode.inverse i)) j = _
  rw [TreeCode.encode_inverse]

theorem child {x t : Tm} {i j : Nat} (h : code x < code t) (e : j ≤ i+1) :
    code (x,j) < code (t,i) := by
  change TreeCode.pair (code x) j < TreeCode.pair (code t) i
  by_cases p : code x + j < code t + i
  · exact TreeCode.pairLt p
  unfold TreeCode.pair
  rw [show code x + j = code t + i by omega]
  omega


namespace C

private abbrev read := TreeCode.inverse

private theorem read_ok (n : Nat) : code (read n) = n := TreeCode.encode_inverse n

private theorem readTerm {n : σ → Nat} (h : C a n) : C a (fun i => read (n i)) :=
  ofCode _ (h.congr fun _ => (read_ok _).symm)

theorem casesTm {t : σ → Tm} {f : σ → β} (ht : C a t)
    (v : ∀ {δ : Type} (k : δ → σ) {x : δ → Nat}, C (fun i => a (k i)) x →
      (∀ i, t (k i) = Tm.var (x i)) → C (fun i => a (k i)) (fun i => f (k i)))
    (l : ∀ {δ : Type} (k : δ → σ) {x : δ → Tm}, C (fun i => a (k i)) x →
      (∀ i, t (k i) = Tm.lam (x i)) → C (fun i => a (k i)) (fun i => f (k i)))
    (p : ∀ {δ : Type} (k : δ → σ) {x y : δ → Tm}, C (fun i => a (k i)) x →
      C (fun i => a (k i)) y → (∀ i, t (k i) = Tm.app (x i) (y i)) →
      C (fun i => a (k i)) (fun i => f (k i))) :
    C a f := by
  have u := ht.num
  apply (u.mod3.eq (const _ 0)).casesBool
  · apply v Subtype.val (u.div3.reindex Subtype.val)
    intro i
    have e := of_decide_eq_true i.property
    apply TreeCode.injective
    change code (t i.val) = 3*(code (t i.val)/3)
    omega
  · have w := u.reindex (fun i : {i // decide (code (t i) % 3 = 0) = false} => i.val)
    apply (w.mod3.eq (const _ 1)).casesBool
    · apply l (fun i => Subtype.val (Subtype.val i)) (readTerm (w.div3.reindex Subtype.val))
      intro i
      have e := of_decide_eq_true i.property
      apply TreeCode.injective
      change code (t i.val.val) = 3*code (read (code (t i.val.val)/3))+1
      rw [read_ok]
      omega
    · have b := w.div3
      apply p (fun i => Subtype.val (Subtype.val i)) (readTerm (b.unpairL.reindex Subtype.val))
        (readTerm (b.unpairR.reindex Subtype.val))
      intro i
      have e := of_decide_eq_false i.property
      have z := of_decide_eq_false i.val.property
      apply TreeCode.injective
      let n := code (t i.val.val)
      change n = 3*TreeCode.pair (code (read (TreeCode.splitPair (n/3)).1)) (code (read (TreeCode.splitPair (n/3)).2))+2
      rw [read_ok,read_ok]
      obtain ⟨x,y,h⟩ := TreeCode.pairOnto (n/3)
      rw [← h,TreeCode.split_pair]
      change n = 3*TreeCode.pair x y + 2
      change n % 3 ≠ 1 at e
      change n % 3 ≠ 0 at z
      omega

end C
end FrontierResearch.Eff
