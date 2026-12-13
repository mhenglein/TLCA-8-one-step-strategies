import FrontierResearch.LiftHeadCycle

/-! The second case of Count.obstruction cannot occur. The remaining
case requires an infinite family of internal periodic descendants. -/
namespace FrontierResearch.LiftHead
open Count
open Beta Tm Cofinal Strategy
variable {x y z u v w a b t : Tm}
open Protect Block Ends
open Tail (G)
open Ray (stage develops targets)
variable {l : List Tm}

open DirectedReturn Diagonal

theorem few (d : Infinite x) (h : Narrow x) (l : List Tm) :
    Almost (fun t => Periodic t → ¬ Cross x l t) := by
  let P := fun v t => G.Red x v → ∀ z, Path Head v z → ¬ Miss l z →
    Periodic t → ¬ Path Inner z t
  have a : Almost (fun t => ∀ v ∈ l.flatMap targets, P v t) := by
    apply Almost.all (P := P)
    intro v _
    by_cases e : G.Red x v
    · obtain ⟨k,g⟩ := prior (driftAfter d h e) l
      exact (far (x := v) (fun _ p => h _ (e.trans p)) k).imp
        fun _ j _ z r m p => j p _ (g z r m) (headRed r)
    exact ⟨[],fun _ _ r => (e r).elim⟩
  apply a.imp
  rintro t g p ⟨u,m,r,z,⟨v,i,j⟩,b,w⟩
  exact g v (List.mem_flatMap.mpr ⟨u,m,Ray.finite i⟩)
    (r.trans (toPath (par_imp_multi i))) z j b p w

theorem clear (d : Infinite x) (h : Narrow x) : ¬ Caught x := by
  rintro ⟨l,f⟩
  obtain ⟨k,j⟩ := few d h l
  obtain ⟨t,m,⟨i,p⟩,b⟩ := d k
  have pt : Periodic t := ⟨i,p⟩
  have r := reaches G pt.recurs m
  apply j t b pt
  apply crossing p r (fun n => driftAfter d h (r.trans (develops t n)))
  intro n a
  obtain ⟨_,g,q⟩ := f _ ⟨tr G m (down G (develops t n)),i,Phase.shift p n⟩
  exact a _ g q

theorem escapeAt (d : Infinite x) (h : Narrow x) : EscapeAt x :=
  Count.escape h (clear d h)

theorem obstruction (n : ¬ ProtectBeta.Goal) :
    ∃ b a, let x := app (lam b) a
           Closed x ∧ Periodic x ∧ Infinite x ∧ ¬ EscapeAt x ∧
             ∃ u, G.Red x u ∧ Closed u ∧ Recurrent G u ∧ Wide u := by
  obtain ⟨b,a,c,p,d,f,r⟩ := Count.obstruction n
  exact ⟨b,a,c,p,d,f,r.resolve_right fun q => f (escapeAt d q.1)⟩

end FrontierResearch.LiftHead
