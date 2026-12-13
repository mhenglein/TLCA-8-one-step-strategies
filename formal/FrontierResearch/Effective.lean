import FrontierResearch.TreeCode

/-! Numerical realizers for families of finite data. A family may be
indexed by any type. One and the same program reads its numerical input
at every index. Its behavior away from those inputs is irrelevant. -/
namespace FrontierResearch.Eff
open Recursive Beta

class Numbered (α : Type) where
  code : α → Nat
  inj : ∀ {x y}, code x = code y → x = y

export Numbered (code)

instance : Numbered Nat := ⟨id,fun h => h⟩
instance : Numbered Bool where
  code b := if b then 1 else 0
  inj := by intro x y; cases x <;> cases y <;> simp
instance : Numbered Tm := ⟨TreeCode.encode,TreeCode.injective⟩

variable {σ τ α β : Type} [Numbered α] [Numbered β]

instance : Numbered (α × β) where
  code x := TreeCode.pair (code x.1) (code x.2)
  inj h := Prod.ext (Numbered.inj (TreeCode.pairInj h).1) (Numbered.inj (TreeCode.pairInj h).2)

instance : Numbered (Option α) where
  code x := Option.elim x 0 (fun v => code v + 1)
  inj := by
    intro x y h
    cases x <;> cases y <;> simp [Option.elim] at h ⊢
    exact Numbered.inj h

def listCode : List α → Nat
  | [] => 0
  | x::xs => TreeCode.pair (code x) (listCode xs) + 1

instance : Numbered (List α) where
  code := listCode
  inj := by
    intro x y h
    induction x generalizing y with
    | nil => cases y <;> simp [listCode] at h ⊢
    | cons x xs ih =>
      cases y <;> simp [listCode] at h ⊢
      obtain ⟨l,r⟩ := TreeCode.pairInj h
      exact ⟨Numbered.inj l,ih r⟩

instance {p : α → Prop} : Numbered (Subtype p) :=
  ⟨fun u => code u.val,fun h => Subtype.ext (Numbered.inj h)⟩

def unpair (n : Nat) := ((Diagonal.unpair n).2,(Diagonal.unpair n).1)

theorem unpair_pair (i j : Nat) : unpair (TreeCode.pair i j) = (i,j) := by
  have t (k) : Diagonal.unpair (TreeCode.tri k) = (k,0) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [TreeCode.tri,Diagonal.unpair,Diagonal.across ih 0 k (by omega)]
  unfold unpair TreeCode.pair
  rw [Diagonal.across (t (i+j)) j i (by omega)]

def C (a : σ → Nat) (f : σ → α) :=
  ∃ p : Code 1, ∀ x, run p (fun _ => a x) (code (f x))

namespace C
variable {a b : σ → Nat} {f g : σ → α}

theorem input (a : σ → Nat) : C a a :=
  ⟨.proj 0,fun _ => by rw [run]; rfl⟩

theorem const (a : σ → Nat) (x : α) : C a (fun _ => x) :=
  ⟨constant 1 (code x),fun _ => constantRun _ _⟩

theorem congr (hf : C a f) (e : ∀ x, f x = g x) : C a g := funext e ▸ hf

theorem reindex (hf : C a f) (r : τ → σ) :
    C (fun t => a (r t)) (fun t => f (r t)) := by
  obtain ⟨p,h⟩ := hf
  exact ⟨p,fun t => h (r t)⟩

theorem rebase (hf : C a f) (h : C b a) : C b f := by
  obtain ⟨p,r⟩ := hf
  obtain ⟨q,s⟩ := h
  exact ⟨.comp p (fun _ => q),fun x => by
    rw [run]; exact ⟨fun _ => a x,fun _ => s x,r x⟩⟩

theorem num (hf : C a f) : C a (fun x => code (f x)) := hf

theorem ofCode (f : σ → α) (h : C a (fun x => code (f x))) : C a f := h

theorem unary {f : σ → Nat} {u : Nat → Nat} (hf : C a f) (h : Unary u) :
    C a (fun x => u (f x)) := by
  obtain ⟨p,r⟩ := h
  exact rebase (a := f) ⟨p, fun x => (r _ _).mpr rfl⟩ hf

theorem binary {f g : σ → Nat} {u} (hf : C a f) (hg : C a g) (h : Binary u) :
    C a (fun x => u (f x) (g x)) := by
  obtain ⟨p,r⟩ := h
  obtain ⟨q,s⟩ := hf
  obtain ⟨t,v⟩ := hg
  refine ⟨.comp p (push q (fun _ => t)),fun x => ?_⟩
  rw [run]
  refine ⟨push (f x) (fun _ => g x),?_,(r _ _).mpr rfl⟩
  intro i
  cases i using Fin.cases with
  | zero => exact s x
  | succ i => exact v x

theorem pair {g : σ → β} (hf : C a f) (hg : C a g) :
    C a (fun x => (f x,g x)) := ofCode _ (hf.num.binary hg.num TreeCode.pairRec)

theorem succ {f : σ → Nat} (hf : C a f) : C a (fun x => f x + 1) := hf.unary successor
theorem add {f g : σ → Nat} (hf : C a f) (hg : C a g) :
    C a (fun x => f x + g x) := hf.binary hg TreeCode.addRec

theorem some (hf : C a f) : C a (fun x => Option.some (f x)) := ofCode _ hf.num.succ
theorem cons {g : σ → List α} (hf : C a f) (hg : C a g) :
    C a (fun x => f x :: g x) := ofCode _ (hf.pair hg).num.succ

theorem iter (F : σ → Nat → α) (base : C a (fun x => F x 0))
    (step : C (fun u : σ × Nat => TreeCode.pair (a u.1) (TreeCode.pair u.2 (code (F u.1 u.2))))
      (fun u => F u.1 (u.2+1))) {n : σ → Nat} (hn : C a n) :
    C a (fun x => F x (n x)) := by
  obtain ⟨p,hp⟩ := base
  obtain ⟨q,hq⟩ := step
  obtain ⟨r,hr⟩ := hn
  have h : TotalRecursive (n := 3) (fun v =>
      TreeCode.pair (v 2) (TreeCode.pair (v 0) (v 1))) :=
    TreeCode.pairRec.sub (projRec 2) (TreeCode.pairRec.sub (projRec 0) (projRec 1))
  obtain ⟨s,hs⟩ := h
  let t : Code 3 := .comp q (fun _ => s)
  refine ⟨.comp (.recn p t) (push r (fun _ => .proj 0)),fun x => ?_⟩
  rw [run]
  refine ⟨push (n x) (fun _ => a x),?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hr x
    | succ i => change run (.proj 0) _ (a x); rw [run]
  · rw [run]
    dsimp only
    generalize n x = k
    induction k with
    | zero => exact .start (hp x)
    | succ k ih =>
      refine .more ih ?_
      rw [show t = .comp q (fun _ => s) from rfl,run]
      exact ⟨_,fun _ => (hs _ _).mpr rfl,hq (x,k)⟩

theorem pred {f : σ → Nat} (hf : C a f) : C a (fun x => Nat.pred (f x)) :=
  hf.unary (iterateRec Nat.pred (f := fun i _ => i) (projRec 0) (fun _ => rfl))


private theorem minus : Binary (fun n v => v - n) := by
  have hpred : Unary Nat.pred :=
    iterateRec Nat.pred (f := fun i _ => i) (projRec 0) (fun _ => rfl)
  obtain ⟨q,hq⟩ := (show TotalRecursive (n := 3) (fun v => Nat.pred (v 1)) from
    hpred.sub (projRec 1))
  apply totalOfRun (.recn (.proj 0) q)
  intro x
  rw [run]
  generalize x 0 = k
  induction k with
  | zero => exact .start (by rw [run]; rfl)
  | succ k ih =>
    apply Iterate.more ih
    apply (hq _ _).mpr
    change x 1 - (k+1) = Nat.pred (x 1 - k)
    rw [Nat.pred_eq_sub_one,Nat.sub_sub]

theorem sub {f g : σ → Nat} (hf : C a f) (hg : C a g) : C a (fun x => f x - g x) :=
  hg.binary hf minus

theorem not {f : σ → Bool} (hf : C a f) : C a (fun x => !(f x)) := by
  apply ofCode
  refine ((const a 1).sub hf.num).congr ?_
  intro x
  cases f x <;> rfl

theorem and {f g : σ → Bool} (hf : C a f) (hg : C a g) : C a (fun x => f x && g x) := by
  apply ofCode
  refine (hf.num.sub hg.not.num).congr ?_
  intro x
  cases f x <;> cases g x <;> rfl

theorem or {f g : σ → Bool} (hf : C a f) (hg : C a g) : C a (fun x => f x || g x) := by
  refine (hf.not.and hg.not).not.congr ?_
  intro x
  cases f x <;> cases g x <;> rfl

theorem le {f g : σ → Nat} (hf : C a f) (hg : C a g) :
    C a (fun x => decide (f x ≤ g x)) := by
  apply ofCode
  refine ((const a 1).sub (hf.sub hg)).congr ?_
  intro x
  by_cases h : f x ≤ g x
  · rw [decide_eq_true h,Nat.sub_eq_zero_of_le h]; rfl
  · rw [decide_eq_false h]
    change _ = 0
    omega

theorem eq [DecidableEq α] (hf : C a f) (hg : C a g) :
    C a (fun x => decide (f x = g x)) := by
  refine ((hf.num.le hg.num).and (hg.num.le hf.num)).congr ?_
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨p,q⟩ => Numbered.inj (Nat.le_antisymm p q),by
    intro h; rw [h]; exact ⟨Nat.le_refl _,Nat.le_refl _⟩⟩


/-- An unchosen branch need not terminate. Recurse on the Boolean tag
with a constant base and a single step that invokes the branch. -/
private theorem mask {b : σ → Bool} (hb : C a b) {v : σ → Nat}
    (h : C (fun z : {x // b x = true} => a z.val) (fun z => v z.val)) :
    C a (fun x => if b x then v x else 0) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := hb
  let t : Code 3 := .comp p (fun _ => .proj 2)
  refine ⟨.comp (.recn .zero t) (push q (fun _ => .proj 0)),fun x => ?_⟩
  rw [run]
  refine ⟨push (code (b x)) (fun _ => a x),?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hq x
    | succ i => change run (.proj 0) _ (a x); rw [run]
  · rw [run]
    dsimp only
    cases e : b x with
    | false => exact .start (by rw [run]; rfl)
    | true =>
      refine Iterate.more (u := 0) (.start (by rw [run])) ?_
      rw [show t = .comp p (fun _ => .proj 2) from rfl,run]
      exact ⟨fun _ => a x,fun _ => by rw [run]; rfl,hp ⟨x,e⟩⟩

theorem casesBool {b : σ → Bool} (hb : C a b) {f : σ → α}
    (ht : C (fun z : {x // b x = true} => a z.val) (fun z => f z.val))
    (he : C (fun z : {x // b x = false} => a z.val) (fun z => f z.val)) : C a f := by
  have t := hb.mask (v := fun x => code (f x)) ht.num
  have e := hb.not.mask (v := fun x => code (f x)) (he.num.reindex
    (fun z : {x // (!b x) = true} => ⟨z.val,by simpa using z.property⟩))
  apply ofCode
  exact (t.add e).congr fun x => by cases b x <;> simp

theorem cond {b : σ → Bool} (hb : C a b) (ht : C a f) (he : C a g) :
    C a (fun x => if b x then f x else g x) := by
  apply hb.casesBool
  · exact (ht.reindex Subtype.val).congr fun x => by simp [x.property]
  · exact (he.reindex Subtype.val).congr fun x => by simp [x.property]

theorem isSome {f : σ → Option α} (hf : C a f) : C a (fun x => (f x).isSome) := by
  refine (hf.num.eq (const a 0)).not.congr ?_
  intro x
  cases f x with
  | none => rfl
  | some y => change (!decide (code y + 1 = 0)) = true; simp

theorem getD {f : σ → Option α} (hf : C a f) (hg : C a g) :
    C a (fun x => (f x).getD (g x)) := by
  apply ofCode
  exact (hf.isSome.cond hf.num.pred hg.num).congr fun x => by cases f x <;> rfl

theorem isEmpty {f : σ → List α} (hf : C a f) : C a (fun x => (f x).isEmpty) := by
  refine (hf.num.eq (const a 0)).congr ?_
  intro x
  cases f x with
  | nil => rfl
  | cons y ys => change decide (TreeCode.pair _ _ + 1 = 0) = false; simp

/-- Realize an exact first successful index using strict minimization. -/
theorem least {p : σ → Nat → Bool} {v : σ → Nat}
    (test : C (fun z : σ × Nat => TreeCode.pair (a z.1) z.2) (fun z => p z.1 z.2))
    (ok : ∀ x, p x (v x) = true) (prior : ∀ x i, i < v x → p x i = false) :
    C a v := by
  obtain ⟨t,ht⟩ := test.not
  obtain ⟨r,hr⟩ := (show TotalRecursive (n := 2)
      (fun y => TreeCode.pair (y 1) (y 0)) from TreeCode.pairRec.sub (projRec 1) (projRec 0))
  refine ⟨.mu (.comp t (fun _ => r)), fun x => ?_⟩
  rw [run,search_iff]
  have atIndex (i) : run (.comp t (fun _ => r)) (push i (fun _ => a x)) (code (!(p x i))) := by
    rw [run]; exact ⟨_,fun _ => (hr _ _).mpr rfl, ht (x,i)⟩
  refine ⟨Nat.zero_le _,?_,?_⟩
  · have h := atIndex (v x)
    rw [ok] at h
    exact h
  · intro i _ hi
    have h := atIndex i
    rw [prior x i hi] at h
    exact ⟨0,h⟩


/-- Compute the index of an interval with known increasing endpoints. -/
private theorem bucket (F t : Nat → Nat) (ht : Unary t)
    (strict : ∀ k, t k < t (k+1))
    (lo : ∀ i, t (F i) ≤ i) (hi : ∀ i, i < t (F i + 1)) : Unary F := by
  have mono {i j} (h : i ≤ j) : t i ≤ t j := by
    induction h with
    | refl => exact Nat.le_refl _
    | @step k _ ih => exact Nat.le_trans ih (Nat.le_of_lt (strict k))
  apply iterateRec _ (f := fun i v => v + (1 - (t (v+1) - (i+1))))
  · exact TreeCode.addRec.sub (projRec 1) (minus.sub
      (minus.sub (successor.sub (projRec 0)) (ht.sub (successor.sub (projRec 1))))
      (totalConstant 2 1))
  · intro i
    have l := lo i
    have u := hi i
    have r := lo (i+1)
    have s := hi (i+1)
    have g : F i ≤ F (i+1) := by
      apply Nat.le_of_not_lt; intro h
      have m : t (F (i+1) + 1) ≤ t (F i) := mono h
      omega
    have h : F (i+1) ≤ F i + 1 := by
      apply Nat.le_of_not_lt; intro h
      have m : t (F i+1+1) ≤ t (F (i+1)) := mono h
      have := strict (F i+1)
      omega
    by_cases e : F (i+1) = F i
    · rw [e] at s; omega
    · have j : F (i+1) = F i + 1 := by omega
      rw [j] at r; omega

theorem div3 {f : σ → Nat} (hf : C a f) : C a (fun x => f x / 3) :=
  hf.unary (bucket (fun i => i/3) (fun n => 3*n) TreeCode.triple
    (by intro i; omega) (by intro i; omega) (by intro i; omega))

theorem mod3 {f : σ → Nat} (hf : C a f) : C a (fun x => f x % 3) :=
  (hf.sub (hf.div3.unary TreeCode.triple)).congr fun _ => by omega

def diag (i : Nat) := (unpair i).1 + (unpair i).2

theorem diagRec : Unary diag := by
  apply bucket _ TreeCode.tri TreeCode.triRec
  · intro i; rw [TreeCode.tri]; omega
  · intro i
    obtain ⟨m,n,rfl⟩ := TreeCode.pairOnto i
    simp only [diag,unpair_pair]
    exact Nat.le_add_right _ _
  · intro i
    obtain ⟨m,n,rfl⟩ := TreeCode.pairOnto i
    rw [diag,unpair_pair]
    change TreeCode.tri (m+n) + m < TreeCode.tri (m+n+1)
    rw [TreeCode.tri]
    omega

theorem unpairL {f : σ → Nat} (hf : C a f) : C a (fun x => (unpair (f x)).1) := by
  refine (hf.sub ((hf.unary diagRec).unary TreeCode.triRec)).congr ?_
  intro x
  obtain ⟨m,n,e⟩ := TreeCode.pairOnto (f x)
  rw [← e,diag,unpair_pair]
  change TreeCode.tri (m+n) + m - TreeCode.tri (m+n) = m
  omega

theorem unpairR {f : σ → Nat} (hf : C a f) : C a (fun x => (unpair (f x)).2) :=
  ((hf.unary diagRec).sub hf.unpairL).congr fun x => by unfold diag; omega


theorem left {a b : σ → Nat} : C (fun x => TreeCode.pair (a x) (b x)) a :=
  (input _).unpairL.congr fun _ => by rw [unpair_pair]

theorem right {a b : σ → Nat} : C (fun x => TreeCode.pair (a x) (b x)) b :=
  (input _).unpairR.congr fun _ => by rw [unpair_pair]

theorem fst {f : σ → α × β} (hf : C a f) : C a (fun x => (f x).1) :=
  ofCode _ (left.rebase hf.num)
theorem snd {f : σ → α × β} (hf : C a f) : C a (fun x => (f x).2) :=
  ofCode _ (right.rebase hf.num)

theorem head? {f : σ → List α} (hf : C a f) : C a (fun x => (f x).head?) := by
  apply ofCode
  refine (hf.isEmpty.cond (const a 0) hf.num.pred.unpairL.succ).congr ?_
  intro x
  cases f x with
  | nil => rfl
  | cons y ys =>
    change (unpair (TreeCode.pair (code y) (code ys))).1 + 1 = code y + 1
    rw [unpair_pair]

theorem tail {f : σ → List α} (hf : C a f) : C a (fun x => (f x).tail) := by
  apply ofCode
  refine hf.num.pred.unpairR.congr ?_
  intro x
  cases f x with
  | nil => rfl
  | cons y ys =>
    change (unpair (TreeCode.pair (code y) (code ys))).2 = code ys
    rw [unpair_pair]

end C
end FrontierResearch.Eff
