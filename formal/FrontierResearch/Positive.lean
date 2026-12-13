import FrontierResearch.ChainCode
import FrontierResearch.SyntaxCode

/-! Uniform total recursive programs on all numerical inputs. -/
namespace FrontierResearch.Eff
open Cofinal Beta Strategy Enumeration Diagonal ClosedVariants
variable {σ : Type} {a n : σ → Nat} {x y : σ → Tm}

theorem C.decode (hn : C a n) : C a (fun i => Diagonal.decode (n i)) :=
  ((Covered.termsCover hn.unpairR).item hn.unpairL).getD (C.const _ (Tm.var 0))

structure SyntaxOps : Prop where
  steps : C code Beta.steps
  star : C code Beta.star
  size : C code Diagonal.size
  closed : C code (fun t => @decide _ (Restricted.closedDec 0 t))

namespace SyntaxOps

theorem rank (d : SyntaxOps) (hx : C a x) : C a (fun i => Enumeration.rank (x i)) := by
  have j := C.arg (extra a Nat) Nat
  have t := (hx.carry Nat).carry Nat
  have lt : C (extra (extra a Nat) Nat)
      (fun z => decide (Diagonal.size (x z.1.1) < z.2)) :=
    ((d.size.eval t).succ.le j).truth fun _ => by simp [Nat.succ_le_iff]
  exact C.findSeek Covered.nums
    (fun i k => (Probe.check (Diagonal.decode k = x i)).both (.check (Diagonal.size (x i) < k)))
    (fun i => Diagonal.hasCode (x i)) ((j.decode.eq t).and lt)

theorem change (d : SyntaxOps) (hx : C a x) (hy : C a y) :
    C a (fun i => decide (graph.edge (x i) (y i))) := by
  refine ((hy.memL (d.steps.eval hx)).or (hx.memL (d.steps.eval hy))).truth ?_
  intro i
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  exact or_congr (mem_steps_iff_step _ _) (mem_steps_iff_step _ _)

theorem allGraph (d : SyntaxOps) : Ranked graph :=
  ⟨d.rank (C.id Tm),d.change⟩

theorem closedGraph (d : SyntaxOps) : Ranked Restricted.g := by
  refine ⟨d.rank (C.id Tm),?_⟩
  intro δ b x y hx hy
  refine ((d.change hx hy).and ((d.closed.eval hx).eq (d.closed.eval hy))).truth ?_
  intro i
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  letI := Restricted.closedDec 0 (x i)
  letI := Restricted.closedDec 0 (y i)
  exact and_congr Iff.rfl (by rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq])

theorem path (d : SyntaxOps) (hx : C a x) (hy : C a y) (hn : C a n) :
    C a (fun i => (paths syntaxCover StepList (x i) (y i)).test (n i)) := by
  apply C.path (r := fun _ => StepList) Covered.termsCover _ hx hy hn
  intro δ b k s t _ hs ht
  exact ht.memL (d.steps.eval hs)

theorem cert {s : σ → List Tm} (d : SyntaxOps) (hx : C a x) (hs : C a s) (hn : C a n) :
    C a (fun i => (Joining.certTest (x i) (s i)).test (n i)) := by
  have t := C.arg a Tm
  have k := ((d.rank hx).carry Tm).le (d.rank t)
  have l := (d.steps.eval t).universal (p := fun (z : σ × Tm) w => w ∈ s z.1)
    ((C.arg _ Tm).memL ((hs.carry Tm).carry Tm))
  exact (hx.memL hs).and (hs.all (g := fun i v =>
    decide (Enumeration.rank (x i) ≤ Enumeration.rank v) &&
      (decide (∀ w ∈ Beta.steps v, w ∈ s i) && (paths syntaxCover StepList v (x i)).test (n i)))
      (k.and (l.and (d.path t (hx.carry _) (hn.carry _)))))

theorem test (d : SyntaxOps) (hx : C a x) (hn : C a n) :
    C a (fun i => (Joining.test (x i)).test (n i)) :=
  (Covered.lists Covered.termsCover hn).any (g := fun i s =>
    (Joining.certTest (x i) s).test (n i)) (d.cert (hx.carry _) (C.arg _ _) (hn.carry _))

theorem redirect (d : SyntaxOps) {f : Tm → Tm} (hf : C code f) :
    C code (Joining.redirected f) := by
  have t := C.id Tm
  have k := d.steps.find? (g := fun i c => (Joining.test c).test (Enumeration.rank i))
    (d.test (C.arg code Tm) ((d.rank t).carry Tm))
  exact k.getD hf

theorem programs (d : SyntaxOps) :
    EffectiveStrategy A ∧ EffectiveStrategy Joining.C ∧ EffectiveStrategy E ∧
    EffectiveStrategy Restricted.joinStep ∧ EffectiveStrategy Restricted.enumStep := by
  have a : Development betaSystem := ⟨d.steps,d.star⟩
  have e : C code E := d.allGraph.successor room Covered.termsCover (C.id Tm)
  have c : C code Restricted.enumStep :=
    d.closedGraph.successor Restricted.room Covered.termsCover (C.id Tm)
  simp only [effective_iff]
  exact ⟨a.choose Covered.termsCover (C.id Tm),d.redirect e,e,d.redirect c,c⟩
end SyntaxOps

theorem syntaxOps : SyntaxOps :=
  ⟨(C.id Tm).stepList,(C.id Tm).develop,(C.id Tm).tmSize,C.closedAt (C.const _ 0) (C.id Tm)⟩

/-- All five programs terminate on every natural number. The last two
witness the closed-domain versions, with total extensions to open inputs. -/
theorem effectiveStrategies :
    EffectiveStrategy A ∧ EffectiveStrategy Joining.C ∧ EffectiveStrategy E ∧
    EffectiveStrategy Restricted.joinStep ∧ EffectiveStrategy Restricted.enumStep :=
  syntaxOps.programs

end FrontierResearch.Eff
