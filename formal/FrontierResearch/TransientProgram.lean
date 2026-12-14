import FrontierResearch.TransientCode

/-! A right fold visits the free indices from highest to lowest. -/
namespace FrontierResearch.Transient
open Beta Tm Strategy Cofinal Protect Block Eff Ends Ends.Seal
open Diagonal (ClosedAt Closed size)
open Ends.Root (Member)
open Tail (G)
open Ray (stage develops)
open Proper (need least)

variable {x y z u v t w m : Tm} {k n i j r : Nat}

variable {σ : Type} {a k n r : σ → Nat} {t : σ → Tm}

theorem pickCode (ht : C a t) (hk : C a k) (hr : C a r) :
    C a (fun i => pick (t i) (k i) (r i)) := by
  refine C.iter (fun i => index (t i) (k i) (r i)) (C.const _ 0) ?_ ht.tmSize
  let b (z : σ × Nat) :=
    TreeCode.pair (a z.1) (TreeCode.pair z.2 (code (index (t z.1) (k z.1) (r z.1) z.2)))
  have u : C b (fun z => a z.1) := C.left
  have j : C b (fun z => z.2) := C.left.rebase C.right
  have v : C b (fun z => index (t z.1) (k z.1) (r z.1) z.2) :=
    C.ofCode _ (C.right.rebase C.right)
  exact (checkCode (ht.onArgs u) (hk.onArgs u) (hr.onArgs u) v).cond v j.succ

theorem asFold (r k x) : (List.range k).foldr (fun i t => step i r t) x = close r k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [List.range_succ,List.foldr_append,close]; exact ih _

theorem closeCode (hr : C a r) (hk : C a k) (ht : C a t) :
    C a (fun i => close (r i) (k i) (t i)) := by
  have z := C.arg a (Nat × Tm)
  have n := pickCode z.snd z.fst.succ (hr.carry _)
  exact (hk.range.foldr (g := fun i j u => step j (r i) u) ht
    (fillCode z.fst n z.snd)).congr fun _ => asFold _ _ _

open Anchors (Recognizer Enumerable enumerable)
open Names (Roots Initial AtRoots root)
variable {A : Tm → Prop}

def lifted (d : Recognizer A) : Recognizer (Pull A) where
  check x := (Probe.check (root x = true)).both
    (Probe.someOf (p := fun r => Period x r ∧ A (close r (need x) x)) Covered.naturals
      fun r => (Probe.check (stage x (r+1) = x)).both (d.check _))
  code := by
    intro δ a n u hu hn
    have j := C.arg a Nat
    have v := hu.carry Nat
    have g := closeCode j (needCode v) v
    apply ((Names.rootCode hu).eq (C.const _ true)).and
    apply (Covered.nums hn).any (g := fun i r => decide (stage (u i) (r+1) = u i) &&
      (d.check (close r (need (u i)) (u i))).test (n i))
    exact ((C.orbit syntaxOps.star v j.succ).eq v).and (d.code g (hn.carry _))

def restricted (d : Recognizer A) : Recognizer (Restrict A) where
  check x := (Probe.check (need x = 0)).both (d.check x)
  code u n := ((needCode u).eq (C.const _ 0)).and (d.code u n)

def AtClosedRoots :=
  ∃ A, Enumerable A ∧ Roots A ∧ (∀ x, A x → Closed x) ∧ Anchors.Unique A ∧ ClosedInitial A

theorem equivalence : AtRoots ↔ AtClosedRoots := by
  constructor
  · rintro ⟨A,e,h,c,b⟩
    obtain ⟨d⟩ := enumerable.mp e
    exact ⟨Restrict A,enumerable.mpr ⟨restricted d⟩,fun t m => h _ m.2,
      fun t m => (least t 0).mpr (Nat.le_of_eq m.1),
      fun x y p q f g => c _ _ p q f.2 g.2,restrictHits b⟩
  rintro ⟨A,e,h,_,c,b⟩
  obtain ⟨d⟩ := enumerable.mp e
  exact ⟨Pull A,enumerable.mpr ⟨lifted d⟩,roots,unique c,hits h b⟩

theorem criterion : Names.General ↔ AtClosedRoots :=
  Names.equivalence.trans equivalence

theorem strategy (a : AtClosedRoots) : ProtectBeta.Goal :=
  Names.strategy (equivalence.mpr a)

end FrontierResearch.Transient
