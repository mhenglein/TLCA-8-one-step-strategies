import FrontierResearch.Barrier

/-! The bounded probe inspects all beta paths up to depth k.
Confluence makes the two-way bridge labels consistent at all depths. -/
namespace FrontierResearch.Barrier
open Beta Tm Diagonal Enumeration Strategy Cofinal Eff Recursive

namespace BetaProbe

theorem descCode {σ : Type} {a : σ → Nat} {t : σ → Tm} {k : σ → Nat}
    (ht : C a t) (hk : C a k) : C a (fun i => descendants (k i) (t i)) := by
  refine C.iter (fun i n => descendants n (t i)) (ht.cons (C.const _ [])) ?_ hk
  let A (z : σ × Nat) := TreeCode.pair (a z.1)
    (TreeCode.pair z.2 (code (descendants z.2 (t z.1))))
  have h : C A (fun z => descendants z.2 (t z.1)) := C.right.rebase C.right
  exact h.append (h.flatMap (g := fun _ => steps) (C.arg A Tm).stepList)

theorem numeralSteps (n : Nat) : steps (numeral n) = [] := by
  have spineSteps (m : Nat) : steps (Boxes.spine 1 (var 0) m) = [] := by
    induction m with
    | zero => rfl
    | succ m ih => simp [Boxes.spine,steps,rootSteps,ih]
  simp [numeral,steps,spineSteps]

theorem numeralNormal (n : Nat) {u : Tm} (h : Beta.Multi (numeral n) u) : u = numeral n := by
  induction h with
  | refl => rfl
  | @tail b c h e ih =>
    rw [ih] at e
    have no : ¬ Step (numeral n) c := by
      intro q
      have m := (mem_steps_iff_step _ _).mpr q
      rw [numeralSteps n] at m
      exact List.not_mem_nil m
    exact (no e).elim

theorem spine_inj {a : Nat} {t : Tm} {m n : Nat}
    (h : Boxes.spine a t m = Boxes.spine a t n) : m = n := by
  have grow (r : Nat) : size (Boxes.spine a t r) = size t + 2*r := by
    induction r with
    | zero => simp [Boxes.spine]
    | succ r ih => simp [Boxes.spine,size,ih]; omega
  have e := congrArg size h
  rw [grow,grow] at e
  omega

theorem numeral_inj {m n : Nat} (h : numeral m = numeral n) : m = n := by
  apply spine_inj (a := 1) (t := var 0)
  exact Tm.lam.inj (Tm.lam.inj h)

theorem multi_of_mem : ∀ k (t u : Tm), u ∈ descendants k t → Beta.Multi t u
  | 0, t, u, h => by
      simp [descendants] at h
      subst u
      exact .refl _
  | k+1, t, u, h => by
      simp only [descendants,List.mem_append,List.mem_flatMap] at h
      rcases h with h | ⟨v,hv,hu⟩
      · exact multi_of_mem k t u h
      · exact .tail (multi_of_mem k t v hv) ((mem_steps_iff_step _ _).mp hu)

theorem hasTag_sound {t : Tm} {k n : Nat} (h : hasTag t k n = true) :
    Beta.Multi (probe t) (numeral n) := by
  simp only [hasTag,List.any_eq_true] at h
  obtain ⟨u,hu,he⟩ := h
  have eu : u = numeral n := of_decide_eq_true he
  exact eu ▸ multi_of_mem k (probe t) u hu

theorem hasTag_unique {t : Tm} {k l n m : Nat}
    (hn : hasTag t k n = true) (hm : hasTag t l m = true) : n = m := by
  obtain ⟨z,zn,zm⟩ := joined ((Enumeration.graph.reverse (converted (hasTag_sound hn))).trans
    (converted (hasTag_sound hm)))
  exact numeral_inj ((numeralNormal n zn).symm.trans (numeralNormal m zm))

theorem multi_desc {t u : Tm} (h : Beta.Multi t u) :
    ∃ k, u ∈ descendants k t := by
  induction h with
  | refl => exact ⟨0,by simp [descendants]⟩
  | @tail b c h e ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k+1,?_⟩
    simp only [descendants,List.mem_append,List.mem_flatMap]
    exact .inr ⟨b,hk,by exact (mem_steps_iff_step _ _).mpr e⟩

end BetaProbe

namespace Program

open Graph

theorem originCode {σ : Type} {a : σ → Nat} {s : σ → Bool} {t : σ → Tm}
    (hs : C a s) (ht : C a t) : C a (fun i => origin (s i) (t i)) := by
  exact hs.pair (ht.pair (C.const a (none : Option (Bool × Nat))))

theorem armCode {σ : Type} {a : σ → Nat} {s b : σ → Bool} {t : σ → Tm}
    {k : σ → Nat} (hs : C a s) (hb : C a b) (ht : C a t) (hk : C a k) :
    C a (fun i => arm (s i) (b i) (t i) (k i)) := by
  exact hs.pair (ht.pair ((hb.pair hk).some))

theorem tagCode {σ : Type} {a : σ → Nat} {b c : σ → Bool}
    (hb : C a b) (hc : C a c) : C a (fun i => tag (b i) (c i)) := by
  exact (hb.cond (C.const a 2) (C.const a 0)).add
    (hc.cond (C.const a 1) (C.const a 0))

theorem numeralOn {σ : Type} {a : σ → Nat} {n : σ → Nat} (hn : C a n) :
    C a (fun i => numeral (n i)) := by
  obtain ⟨p,hp⟩ := TreeCode.coding.numeralRec
  have h : C (fun i : Nat => i) (fun i => numeral i) := by
    refine ⟨p,?_⟩
    intro i
    exact (hp (fun _ => i) _).mpr rfl
  exact (h.reindex n).rebase hn

theorem hasTagDynamic {σ : Type} {a : σ → Nat} {t : σ → Tm} {k n : σ → Nat}
    (ht : C a t) (hk : C a k) (hn : C a n) :
    C a (fun i => hasTag (t i) (k i) (n i)) := by
  have hd := BetaProbe.descCode (ht.tmApp (numeralOn ht.num)) hk
  have hn' := numeralOn hn
  have he : C (extra a Tm)
      (fun z : σ × Tm => decide (z.2 = numeral (n z.1))) := by
    exact C.eq (C.arg a Tm) (hn'.carry Tm)
  exact hd.any he

theorem singletonCode {σ α : Type} [Numbered α] {a : σ → Nat} {x : σ → α}
    (hx : C a x) : C a (fun i => [x i]) := by
  exact hx.cons (C.const a [])


theorem nextCode : C (code : Vertex → Nat) next := by
  let a : Vertex → Nat := code
  let base (v : Vertex) : List Vertex :=
    [origin v.1 v.2.1, arm v.1 (v.2.2.getD (false,0)).1 v.2.1
      ((v.2.2.getD (false,0)).2 + 1)]
  let left0 (v : Vertex) : List Vertex :=
    if hasTag v.2.1 (v.2.2.getD (false,0)).2
        (tag false (v.2.2.getD (false,0)).1)
    then [arm false false v.2.1 (v.2.2.getD (false,0)).2] else []
  let left1 (v : Vertex) : List Vertex :=
    if hasTag v.2.1 (v.2.2.getD (false,0)).2
        (tag true (v.2.2.getD (false,0)).1)
    then [arm false true v.2.1 (v.2.2.getD (false,0)).2] else []
  let right0 (v : Vertex) : List Vertex :=
    if hasTag v.2.1 (v.2.2.getD (false,0)).2
        (tag (v.2.2.getD (false,0)).1 false)
    then [arm true false v.2.1 (v.2.2.getD (false,0)).2] else []
  let right1 (v : Vertex) : List Vertex :=
    if hasTag v.2.1 (v.2.2.getD (false,0)).2
        (tag (v.2.2.getD (false,0)).1 true)
    then [arm true true v.2.1 (v.2.2.getD (false,0)).2] else []
  let extended (v : Vertex) : List Vertex :=
    if v.1 then base v ++ left0 v ++ left1 v
    else base v ++ right0 v ++ right1 v
  let out (v : Vertex) : List Vertex :=
    if v.2.2.isSome then extended v
    else [arm v.1 false v.2.1 0, arm v.1 true v.2.1 0]
  have hv : C a (fun v : Vertex => v) := C.ofCode _ (C.input a)
  have hs : C a (fun v : Vertex => v.1) := C.fst hv
  have hrest : C a (fun v : Vertex => v.2) := C.snd hv
  have ht : C a (fun v : Vertex => v.2.1) := C.fst hrest
  have ho : C a (fun v : Vertex => v.2.2) := C.snd hrest
  have hsome : C a (fun v : Vertex => v.2.2.isSome) := ho.isSome
  have hp : C a (fun v : Vertex => v.2.2.getD (false,0)) :=
    ho.getD (C.const a (false,0))
  have hb : C a (fun v : Vertex => (v.2.2.getD (false,0)).1) := C.fst hp
  have hk : C a (fun v : Vertex => (v.2.2.getD (false,0)).2) := C.snd hp
  have horigin : C a (fun v : Vertex => [origin v.1 v.2.1]) :=
    singletonCode (originCode hs ht)
  have hnone : C a (fun v : Vertex =>
      [arm v.1 false v.2.1 0, arm v.1 true v.2.1 0]) := by
    have h0 : C a (fun v : Vertex => [arm v.1 false v.2.1 0]) :=
      singletonCode (armCode hs (C.const a false) ht (C.const a 0))
    have h1 : C a (fun v : Vertex => [arm v.1 true v.2.1 0]) :=
      singletonCode (armCode hs (C.const a true) ht (C.const a 0))
    exact h0.append h1
  have hbase : C a (fun v : Vertex => base v) := by
    exact horigin.append (singletonCode (armCode hs hb ht hk.succ))
  have htagLf := hasTagDynamic ht hk (tagCode (C.const a false) hb)
  have htagLt := hasTagDynamic ht hk (tagCode (C.const a true) hb)
  have htagRf := hasTagDynamic ht hk (tagCode hb (C.const a false))
  have htagRt := hasTagDynamic ht hk (tagCode hb (C.const a true))
  have hleft0 : C a (fun v : Vertex => left0 v) := by
    exact (htagLf.cond
      (singletonCode (armCode (C.const a false) (C.const a false) ht hk))
      (C.const a [])).congr (fun _ => rfl)
  have hleft1 : C a (fun v : Vertex => left1 v) := by
    exact (htagLt.cond
      (singletonCode (armCode (C.const a false) (C.const a true) ht hk))
      (C.const a [])).congr (fun _ => rfl)
  have hright0 : C a (fun v : Vertex => right0 v) := by
    exact (htagRf.cond
      (singletonCode (armCode (C.const a true) (C.const a false) ht hk))
      (C.const a [])).congr (fun _ => rfl)
  have hright1 : C a (fun v : Vertex => right1 v) := by
    exact (htagRt.cond
      (singletonCode (armCode (C.const a true) (C.const a true) ht hk))
      (C.const a [])).congr (fun _ => rfl)
  have hext : C a (fun v : Vertex => extended v) := by
    exact hs.cond (((hbase.append hleft0).append hleft1).congr (fun v => by
      rfl)) (((hbase.append hright0).append hright1).congr (fun v => by
      rfl))
  have hout : C a (fun v : Vertex => out v) := by
    exact hsome.cond hext hnone |>.congr (fun v => by simp [out])
  exact hout.congr (fun v => by
    rcases v with ⟨s,⟨t,o⟩⟩
    cases o with
    | none => simp [out,next]
    | some p =>
      rcases p with ⟨b,k⟩
      simp [out,extended,base,left0,left1,right0,right1,next,origin,arm])

end Program

end FrontierResearch.Barrier
