import FrontierResearch.Compute
import FrontierResearch.ListCode

namespace FrontierResearch.Eff
open Cofinal Beta Strategy
variable {σ α β : Type} [Numbered α] [Numbered β]
variable {a : σ → Nat} {x : σ → α} {l : σ → List α}

namespace C

theorem universal {p : σ → α → Prop} [∀ i y, Decidable (p i y)] (hl : C a l)
    (h : C (extra a α) (fun z => decide (p z.1 z.2))) :
    C a (fun i => decide (∀ y ∈ l i, p i y)) :=
  (hl.all (g := fun i y => decide (p i y)) h).truth fun i => by simp

theorem existential {p : σ → α → Prop} [∀ i y, Decidable (p i y)] (hl : C a l)
    (h : C (extra a α) (fun z => decide (p z.1 z.2))) :
    C a (fun i => decide (∃ y ∈ l i, p i y)) :=
  (hl.any (g := fun i y => decide (p i y)) h).truth fun i => by simp

theorem memL [DecidableEq α] (hx : C a x) (hl : C a l) :
    C a (fun i => decide (x i ∈ l i)) :=
  (hl.any (g := fun i y => decide (x i = y)) ((hx.carry α).eq (arg a α))).truth fun _ => by simp

theorem subset [DecidableEq α] {m : σ → List α} (hl : C a l) (hm : C a m) :
    C a (fun i => decide (l i ⊆ m i)) :=
  (hl.all (g := fun i y => decide (y ∈ m i)) ((arg a α).memL (hm.carry α))).truth fun i => by
    simp only [List.all_eq_true, decide_eq_true_eq]; exact ⟨fun h _ => h _,fun h _ => @h _⟩

theorem findSeek {p : σ → α → Prop} {u : Cover α} (cov : Covered u)
    (v : ∀ x y, Probe (p x y)) (h : ∀ x, ∃ y, p x y)
    (test : C (extra (extra a Nat) α) (fun z => (v z.1.1 z.2).test z.1.2)) :
    C a (fun x => (Probe.seek u (v x) (h x)).val) :=
  seek u v h ((cov (arg a Nat)).find? (g := fun (z : σ × Nat) y => (v z.1 y).test z.2) test)

end C

namespace Covered

theorem prod {u : Cover α} {v : Cover β} (hu : Covered u) (hv : Covered v) :
    Covered (u.prod v) := by
  intro σ a n hn
  apply (hu hn).flatMap (g := fun i x => (v.atDepth (n i)).map fun y => (x,y))
  exact ((hv hn).carry α).map (g := fun (z : σ × α) y => (z.2,y))
    (((C.arg a α).carry β).pair (C.arg _ β))

theorem lists {u : Cover α} (hu : Covered u) : Covered u.lists := by
  intro σ a n hn
  apply C.loop u.words hn
  intro δ d i hi h
  exact (C.const d ([] : List α)).cons ((hu hi).flatMap
    (g := fun x y => (u.words (i x)).map (y :: ·))
    ((h.carry α).map (g := fun (t : δ × α) ys => t.2 :: ys)
      (((C.arg d α).carry (List α)).cons (C.arg _ (List α)))))

theorem termsCover : Covered syntaxCover := by
  intro σ a n hn
  apply C.loop terms hn
  intro δ d i hi h
  have v : C d (fun t => (List.range (i t + 1)).map Tm.var) :=
    hi.succ.range.map (g := fun _ => Tm.var) (C.ofCode _ ((C.arg d Nat).unary TreeCode.triple))
  have l : C d (fun t => (terms (i t)).map Tm.lam) :=
    h.map (g := fun _ => Tm.lam) (C.ofCode _ ((C.arg d Tm).num.unary TreeCode.triple).succ)
  have p : C d (fun t => (terms (i t)).flatMap fun x => (terms (i t)).map (Tm.app x)) :=
    h.flatMap (g := fun t x => (terms (i t)).map (Tm.app x))
      ((h.carry Tm).map (g := fun z : δ × Tm => Tm.app z.2) (C.ofCode _
        ((((C.arg d Tm).carry Tm).pair (C.arg _ Tm)).num.unary TreeCode.triple).succ.succ))
  exact (v.append l).append p

def naturals : Cover Nat :=
  ⟨fun n => List.range (n+1),fun k => ⟨k,fun _ h => List.mem_range.mpr (by omega)⟩⟩

theorem nums : Covered naturals := by
  intro σ a n hn
  exact hn.succ.range

end Covered
end FrontierResearch.Eff
