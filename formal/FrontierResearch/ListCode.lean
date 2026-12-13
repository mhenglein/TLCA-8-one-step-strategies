import FrontierResearch.Compute

/-! One right fold suffices for the finite-list operations. After i
iterations the accumulator represents the suffix at position code - i.
Excess padding gives empty suffixes. The fold function is only evaluated
on actual elements, so its domain may exclude all other inputs. -/
namespace FrontierResearch.Eff.C
variable {σ α β : Type} [Numbered α] [Numbered β] {a : σ → Nat} {f : σ → List α}

theorem lengthBound (l : List α) : l.length ≤ code l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons y l ih =>
    have k := TreeCode.pairLarge (code y) (code l)
    change l.length + 1 ≤ TreeCode.pair (code y) (code l) + 1
    omega

theorem foldr {g : σ → α → β → β} {b : σ → β} (hf : C a f) (hb : C a b)
    (hg : C (extra a (α × β)) (fun u => g u.1 u.2.1 u.2.2)) :
    C a (fun x => (f x).foldr (g x) (b x)) := by
  let k x := code (f x)
  let F x i := ((f x).drop (k x - i)).foldr (g x) (b x)
  have base : C a (fun x => F x 0) := hb.congr fun x => by
    simp [F,k,List.drop_eq_nil_of_le (lengthBound _)]
  let A (z : σ × Nat) := TreeCode.pair (a z.1) (TreeCode.pair z.2 (code (F z.1 z.2)))
  have h : C A (fun z => F z.1 (z.2+1)) := by
    have u : C A (fun z => a z.1) := left
    have i : C A (fun z => z.2) := left.rebase right
    have r : C A (fun z => F z.1 z.2) := ofCode _ (right.rebase right)
    have l := hf.onArgs (r := Prod.fst) u
    let j (z : σ × Nat) := k z.1 - (z.2+1)
    have m : C A (fun z => (f z.1)[j z]?) := l.item (l.num.sub i.succ)
    let ok (z : σ × Nat) := decide (z.2+1 ≤ k z.1) && (f z.1)[j z]?.isSome
    have d : C A ok := (i.succ.le l.num).and m.isSome
    apply d.casesBool
    · let D := {z // ok z = true}
      have p (z : D) : z.val.2 < k z.val.1 ∧ j z.val < (f z.val.1).length := by
        simpa [ok,Nat.succ_le_iff] using z.property
      let e (z : D) := (f z.val.1)[j z.val]'(p z).2
      have ce : C (fun z : D => A z.val) e :=
        (m.reindex Subtype.val).fromSome fun z => List.getElem?_eq_getElem (p z).2
      refine (hg.supply (r := fun z : D => (z.val.1,e z,F z.val.1 z.val.2))
        (u.reindex Subtype.val) (ce.pair (r.reindex Subtype.val))).congr ?_
      intro z
      have q := (p z).1
      have eq : k z.val.1 - z.val.2 = j z.val + 1 := by unfold j; omega
      dsimp only [F,e]
      rw [eq,List.drop_eq_getElem_cons (p z).2]
      rfl
    · refine (r.reindex Subtype.val).congr ?_
      intro z
      have p : z.val.2 < k z.val.1 → (f z.val.1).length ≤ j z.val := by
        simpa [ok,Nat.succ_le_iff] using z.property
      by_cases t : z.val.2 < k z.val.1
      · have l := p t
        unfold j at l
        dsimp only [F]
        rw [List.drop_eq_nil_of_le l,List.drop_eq_nil_of_le (Nat.le_trans l (by omega))]
      · exact congrArg (fun i => ((f z.val.1).drop i).foldr (g z.val.1) (b z.val.1))
          (show k z.val.1 - z.val.2 = k z.val.1 - (z.val.2+1) by omega)
  exact (iter F base h hf.num).congr fun _ => by simp [F,k]


theorem append {m : σ → List α} (hf : C a f) (hm : C a m) : C a (fun x => f x ++ m x) := by
  have z := arg a (α × List α)
  exact (hf.foldr (g := fun _ => List.cons) hm (z.fst.cons z.snd)).congr
    fun _ => by simp

theorem range {n : σ → Nat} (hn : C a n) : C a (fun x => List.range (n x)) := by
  apply loop List.range hn
  intro δ d i hi h
  exact (h.append (hi.cons (const _ []))).congr fun _ => List.range_succ.symm

theorem map {g : σ → α → β} (hf : C a f)
    (hg : C (extra a α) (fun u => g u.1 u.2)) :
    C a (fun x => (f x).map (g x)) := by
  have z := arg a (α × List β)
  have h := hg.supply (r := fun u : σ × α × List β => (u.1,u.2.1)) left z.fst
  exact (hf.foldr (g := fun i x l => g i x :: l) (const _ []) (h.cons z.snd)).congr
    fun _ => List.map_eq_foldr.symm

theorem flatMap {g : σ → α → List β} (hf : C a f)
    (hg : C (extra a α) (fun u => g u.1 u.2)) :
    C a (fun x => (f x).flatMap (g x)) := by
  have z := arg a (α × List β)
  have h := hg.supply (r := fun u : σ × α × List β => (u.1,u.2.1)) left z.fst
  refine (hf.foldr (g := fun i x l => g i x ++ l) (const _ []) (h.append z.snd)).congr ?_
  intro i
  induction f i with
  | nil => rfl
  | cons _ _ ih => rw [List.foldr_cons,List.flatMap_cons,ih]

variable {g : σ → α → Bool}

theorem all (hf : C a f) (hg : C (extra a α) (fun u => g u.1 u.2)) :
    C a (fun x => (f x).all (g x)) := by
  have z := arg a (α × Bool)
  have h := hg.supply (r := fun u : σ × α × Bool => (u.1,u.2.1)) left z.fst
  refine (hf.foldr (g := fun i x b => g i x && b) (const _ true) (h.and z.snd)).congr ?_
  intro i
  induction f i with
  | nil => rfl
  | cons _ _ ih => rw [List.foldr_cons,List.all_cons,ih]

theorem any (hf : C a f) (hg : C (extra a α) (fun u => g u.1 u.2)) :
    C a (fun x => (f x).any (g x)) := by
  have z := arg a (α × Bool)
  have h := hg.supply (r := fun u : σ × α × Bool => (u.1,u.2.1)) left z.fst
  refine (hf.foldr (g := fun i x b => g i x || b) (const _ false) (h.or z.snd)).congr ?_
  intro i
  induction f i with
  | nil => rfl
  | cons _ _ ih => rw [List.foldr_cons,List.any_cons,ih]

theorem find? (hf : C a f) (hg : C (extra a α) (fun u => g u.1 u.2)) :
    C a (fun x => (f x).find? (g x)) := by
  have z := arg a (α × Option α)
  have h := hg.supply (r := fun u : σ × α × Option α => (u.1,u.2.1)) left z.fst
  refine (hf.foldr (g := fun i x v => if g i x then Option.some x else v)
    (const _ none) (h.cond z.fst.some z.snd)).congr ?_
  intro i
  induction f i with
  | nil => rfl
  | cons x _ ih => rw [List.foldr_cons,List.find?_cons,ih]; cases g i x <;> rfl

end FrontierResearch.Eff.C
