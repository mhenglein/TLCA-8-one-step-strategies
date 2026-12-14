import FrontierResearch.SphereCheck

/-! Code for the bounded test on every input, including a wrong proposed period. -/
namespace FrontierResearch.Sphere
open Beta Cofinal Strategy Protect Block Ends
open Tail (G)
open Ray (stage)
open Boundary (image inImage)
open Eff
variable {δ : Type} {a k n m d : δ → Nat} {x s : δ → Tm} {l : δ → List Tm}

theorem regionCode (hx : C a x) (hn : C a n) : C a (fun i => region (x i) (n i)) := by
  refine C.iter (fun i => region (x i)) (hx.cons (C.const _ [])) ?_ hn
  exact Boundary.imageCode.eval (C.ofCode (fun z : δ × Nat => region (x z.1) z.2)
    (C.right.rebase C.right))

theorem costCode (hl : C a l) (hk : C a k) : C a (fun i => (l i).length * k i) := by
  have h := hl.foldr (g := fun i _ r => r + k i) (C.const _ 0)
    ((C.arg a (Tm × Nat)).snd.add (hk.carry _))
  apply h.congr
  intro i
  induction l i with
  | nil => simp
  | cons _ _ ih => simp [ih,Nat.succ_mul]

theorem selectCode {f : δ → Tm → Bool} (hl : C a l)
    (hf : C (extra a Tm) (fun z => f z.1 z.2)) : C a (fun i => (l i).filter (f i)) := by
  have h := hl.flatMap (g := fun i t => if f i t then [t] else [])
    (hf.cond ((C.arg a Tm).cons (C.const _ [])) (C.const _ []))
  apply h.congr
  intro i
  induction l i with
  | nil => rfl
  | cons t b ih => cases e : f i t <;> simp [e,ih]

theorem layerCode (hx : C a x) (hk : C a k) (hn : C a n) :
    C a (fun i => layer (x i) (k i) (n i)) := by
  have b := regionCode hx hn.succ
  let f (i : δ) (t : Tm) := (List.range ((region (x i) (n i+1)).length * (k i+1))).any
      fun j => decide (stage t (j+1) = t)
  apply selectCode (f := fun i t => !(decide (t ∈ region (x i) (n i))) && f i t) b
  have t := C.arg a Tm
  apply (t.memL ((regionCode hx hn).carry _)).not.and
  apply ((costCode b hk.succ).carry Tm).range.any
    (g := fun v j => decide (stage v.2 (j+1) = v.2))
  exact (C.orbit syntaxOps.star (t.carry Nat) (C.arg _ Nat).succ).eq (t.carry Nat)

theorem routesCode (hl : C a l) (hs : C a s) (hd : C a d) :
    C a (fun i => routes (l i) (s i) (d i)) := by
  refine C.iter (fun i => routes (l i) (s i)) (hs.cons (C.const _ [])) ?_ hd
  let A (z : δ × Nat) := TreeCode.pair (a z.1) (TreeCode.pair z.2 (code (routes (l z.1) (s z.1) z.2)))
  have r : C A (fun z => routes (l z.1) (s z.1) z.2) := C.right.rebase C.right
  have b : C A (fun z => l z.1) := hl.onArgs (r := Prod.fst) C.left
  have u := C.arg A Tm
  exact r.append (r.flatMap (g := fun z : δ × Nat => options (l z.1))
    ((u.memL (b.carry Tm)).cond (C.const _ []) u.stepList))

theorem trialCode (hx : C a x) (hk : C a k) (hn : C a n) (hm : C a m) (hd : C a d) :
    C a (fun i => trial (x i) (k i) (n i) (m i) (d i)) := by
  have b := layerCode hx hk hm
  apply (b.eq (C.const _ [])).or
  apply (layerCode hx hk hn).any (g := fun i t =>
    decide (layer (x i) (k i) (m i) ⊆ routes (region (x i) (n i)) t (d i)))
  exact (b.carry Tm).subset (routesCode ((regionCode hx hn).carry _) (C.arg _ Tm) (hd.carry _))

theorem checkCode (hx : C a x) (hk : C a k) (hn : C a n) (hd : C a d) :
    C a (fun i => check (x i) (k i) (n i) (d i)) := by
  apply (Phase.returnsCode hx hk).and
  apply hd.succ.range.any (g := fun i j => trial (x i) (k i) (n i) (n i+j+1) (d i))
  exact trialCode (hx.carry _) (hk.carry _) (hn.carry _) ((hn.carry _).add (C.arg _ Nat)).succ
    (hd.carry _)

abbrev Input := Tm × Nat × Nat × Nat

def run (z : Input) := check z.1 z.2.1 z.2.2.1 z.2.2.2

theorem onto (n : Nat) : ∃ z : Input, code z = n := by
  obtain ⟨i,j,rfl⟩ := TreeCode.pairOnto n
  obtain ⟨x,rfl⟩ := TreeCode.onto i
  obtain ⟨k,r,rfl⟩ := TreeCode.pairOnto j
  obtain ⟨a,b,rfl⟩ := TreeCode.pairOnto r
  exact ⟨(x,k,a,b),rfl⟩

theorem total : ∃ p : Recursive.Code 1, (∀ n, ∃ v, Recursive.run p (fun _ => n) v) ∧
    ∀ z : Input, Recursive.run p (fun _ => code z) (code (run z)) := by
  have h := C.id Input
  have q : C (code (α := Input)) run := checkCode h.fst h.snd.fst h.snd.snd.fst h.snd.snd.snd
  obtain ⟨p,e⟩ := q
  refine ⟨p,fun n => ?_,e⟩
  obtain ⟨z,rfl⟩ := onto n
  exact ⟨_,e z⟩

end FrontierResearch.Sphere
