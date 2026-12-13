import FrontierResearch.Effective

/-! Binding extra inputs and realizing the *first* successful bounded test. -/
namespace FrontierResearch.Eff
open Cofinal Recursive Beta
variable {σ τ α β : Type} [Numbered α] [Numbered β]

def extra (a : σ → Nat) (β : Type) [Numbered β] (z : σ × β) : Nat :=
  TreeCode.pair (a z.1) (code z.2)

namespace C
variable {a : σ → Nat} {f : σ → α}

theorem carry (hf : C a f) (β : Type) [Numbered β] :
    C (extra a β) (fun z => f z.1) :=
  (hf.reindex Prod.fst).rebase left

theorem arg (a : σ → Nat) (α : Type) [Numbered α] :
    C (extra a α) (fun z => z.2) := ofCode _ right

theorem val {p : α → Prop} {g : σ → Subtype p} (h : C a g) :
    C a (fun z => (g z).val) := ofCode _ h.num

theorem supply {b : τ → Nat} {r : τ → σ × β} {u : σ × β → α}
    (hu : C (extra a β) u) (h₁ : C b (fun t => a (r t).1))
    (h₂ : C b (fun t => (r t).2)) : C b (fun t => u (r t)) :=
  (hu.reindex r).rebase (h₁.pair h₂).num

theorem onArgs {b : τ → Nat} {r : τ → σ} (hf : C a f)
    (h : C b (fun t => a (r t))) : C b (fun t => f (r t)) := (hf.reindex r).rebase h

theorem truth {p : σ → Prop} [d : ∀ x, Decidable (p x)]
    {u : σ → Bool} (hu : C a u) (h : ∀ x, u x = true ↔ p x) :
    C a (fun x => decide (p x)) := hu.congr (fun x => Bool.eq_iff_iff.mpr (by
      rw [decide_eq_true_eq]; exact h x))

theorem calculate {p : σ → Prop} [d : ∀ x, Decidable (p x)]
    {u : σ → Bool} (h : ∀ x, u x = true ↔ p x)
    (hp : C a (fun x => decide (p x))) : C a u :=
  hp.congr fun x => Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact (h x).symm)

theorem fromSome {opt : σ → Option α} (h : C a opt) (e : ∀ x, opt x = Option.some (f x)) :
    C a f := ofCode _ (h.num.pred.congr fun x => by rw [e]; rfl)

/-- The first success specification records the stage and the value without
using a bound from a proof as runtime data. -/
theorem first {test : σ → Nat → Option α}
    (h : C (extra a Nat) (fun z => test z.1 z.2))
    (ok : ∀ x, ∃ i, test x i = Option.some (f x) ∧ ∀ j, j < i → test x j = none) :
    C a f := by
  let D := {z : σ × Nat // test z.1 z.2 = Option.some (f z.1) ∧
    ∀ j, j < z.2 → test z.1 j = none}
  let b (z : D) := a z.val.1
  have hj : C b (fun z => z.val.2) :=
    least (p := fun (z : D) n => (test z.val.1 n).isSome)
      (h.isSome.reindex fun z : D × Nat => (z.1.val.1,z.2))
      (fun z => by rw [z.property.1]; rfl)
      (fun z j e => by rw [z.property.2 j e]; rfl)
  have r : C b (fun z => f z.val.1) :=
    (h.supply (r := fun z : D => z.val) (input b) hj).fromSome fun z => z.property.1
  obtain ⟨p,hp⟩ := r
  refine ⟨p,fun x => ?_⟩
  obtain ⟨i,e⟩ := ok x
  exact hp ⟨(x,i),e⟩

theorem asUnary {f : Nat → Nat} (h : C (fun x : Nat => x) f) : Unary f := by
  obtain ⟨p,h⟩ := h
  apply totalOfRun p
  intro x
  have e : (fun _ : Fin 1 => x 0) = x := by
    funext i
    exact congrArg x (Fin.ext (by omega))
  have r := h (x 0)
  dsimp only at r
  rw [e] at r
  exact r

end C

omit [Numbered α] in
theorem seekSpec {p : α → Prop} (a : Cover α) (f : ∀ x, Probe (p x)) (h : ∃ x,p x)
    (n : Nat) :
    ∃ i, n ≤ i ∧ (a.atDepth i).find? (fun x => (f x).test i) =
      some (Probe.seek a f h n).val ∧
      ∀ j, n ≤ j → j < i → (a.atDepth j).find? (fun x => (f x).test j) = none := by
  induction n using Probe.seek.induct a f h with
  | case1 n x e =>
    refine ⟨n,Nat.le_refl _,?_,fun _ _ _ => by omega⟩
    rw [Probe.seek.eq_1]
    split <;> simp_all
  | case2 n e ih =>
    obtain ⟨i,l,s,t⟩ := ih
    refine ⟨i,by omega,?_,?_⟩
    · rw [Probe.seek.eq_1]
      split <;> simp_all
    · intro j u v
      by_cases eq : j = n
      · exact eq.symm ▸ e
      · exact t j (by omega) v


namespace C
variable {a : σ → Nat}

theorem seek {p : σ → α → Prop} (u : Cover α) (v : ∀ x y, Probe (p x y))
    (h : ∀ x, ∃ y, p x y)
    (test : C (extra a Nat) (fun z =>
      (u.atDepth z.2).find? fun y => (v z.1 y).test z.2)) :
    C a (fun x => (Probe.seek u (v x) (h x)).val) := by
  apply first (test := fun x n => (u.atDepth n).find? fun y => (v x y).test n) test
  intro x
  obtain ⟨i,_,e,t⟩ := seekSpec u (v x) (h x) 0
  exact ⟨i,e,fun j k => t j (Nat.zero_le _) k⟩

/-- The iterator exposes both the index and the value at that index. -/
theorem loop (F : Nat → α) {n : σ → Nat} (hn : C a n)
    (step : ∀ {δ : Type} {d i : δ → Nat}, C d i → C d (fun x => F (i x)) →
      C d (fun x => F (i x + 1))) :
    C a (fun x => F (n x)) := by
  refine iter (fun _ => F) (const _ _) ?_ hn
  have h : C (fun u : σ × Nat => TreeCode.pair (a u.1)
      (TreeCode.pair u.2 (code (F u.2)))) (fun u => TreeCode.pair u.2 (code (F u.2))) := right
  exact step (left.rebase h) (ofCode _ (right.rebase h))

end C

/-- A depth parameter suffices for the entire finite list. -/
def Covered (u : Cover α) :=
  ∀ {σ : Type} {a n : σ → Nat}, C a n → C a (fun z => u.atDepth (n z))


def EffectiveStrategy (f : Tm → Tm) :=
  ∃ F, Unary F ∧ ∀ x, F (TreeCode.encode x) = TreeCode.encode (f x)

theorem effective_iff {f : Tm → Tm} : EffectiveStrategy f ↔ C code f := by
  constructor
  · rintro ⟨F,h,e⟩
    exact C.ofCode _ (((C.input code).unary h).congr e)
  · intro h
    let t := TreeCode.inverse
    have eq (n) : code (t n) = n := TreeCode.encode_inverse n
    have c : C (fun n : Nat => n) (fun n => code (f (t n))) :=
      (h.num.reindex t).rebase ((C.input _).congr fun n => (eq n).symm)
    refine ⟨_,c.asUnary,fun x => ?_⟩
    have hx : t (TreeCode.encode x) = x := TreeCode.injective (eq _)
    simp only [hx]; rfl

theorem C.eval {a : σ → Nat} {f : α → β} (hf : C code f) {x : σ → α} (hx : C a x) :
    C a (fun i => f (x i)) := (hf.reindex x).rebase hx.num

theorem C.id (α : Type) [Numbered α] : C code (fun x : α => x) := ofCode _ (input _)


theorem C.item {l : σ → List α} {i a : σ → Nat} (hl : C a l) (hi : C a i) :
    C a (fun x => (l x)[i x]?) := by
  have h : C a (fun x => (l x).drop (i x)) := by
    refine iter (fun x j => (l x).drop j) hl ?_ hi
    have t : C (fun u : σ × Nat => TreeCode.pair (a u.1)
        (TreeCode.pair u.2 (code ((l u.1).drop u.2)))) (fun u => (l u.1).drop u.2) :=
      ofCode _ (right.rebase right)
    exact t.tail.congr fun _ => by simp [List.tail_drop]
  exact h.head?.congr fun _ => by simp

end FrontierResearch.Eff
