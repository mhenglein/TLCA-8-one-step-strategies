import FrontierResearch.CountDrift

/-! An obstruction must persist after arbitrary finite detours.
The trap here concerns ordinary reductions, not just head steps. -/
namespace FrontierResearch.Count
open Beta Tm Cofinal Strategy
variable {x y z u v w a b t : Tm}
open Protect Block Ends
open Tail (G)
open Ray (stage develops targets)
variable {l : List Tm}

open DirectedReturn Diagonal

def Traps (x : Tm) (l : List Tm) :=
  ∀ s, Root.Member x s → ∀ u, Avoid l s u → ∃ v ∈ l, Path Head u v

theorem trap (h : Narrow x) (n : ¬ EscapeAt x) : ∃ l, Traps x l := by
  apply Classical.byContradiction
  intro q
  apply n
  intro l
  apply Classical.byContradiction
  intro d
  apply q
  refine ⟨l,fun s i u r => ?_⟩
  apply Classical.byContradiction
  intro a
  have miss : Miss l u := fun v k p => a ⟨v,k,p⟩
  have g : G.Red x u := (reaches G i.2.recurs i.1).trans (r.map fun _ _ e => e.1)
  obtain ⟨k,b⟩ := exit (fun _ p => h _ (g.trans p)) miss
  have j : s ∉ l := by
    cases r with
    | nil => exact k
    | cons e _ => exact e.2
  exact d ⟨s,i.1,i.2,j,b.imp fun _ m e p => r.trans (m (tr G (sym G (down G g)) e) p)⟩

theorem Traps.caught (f : Traps x l) : Caught x :=
  ⟨l,fun s e => f s e s (.nil _)⟩

theorem Traps.barrier (f : Traps x l) (a : Infinite x) (h : Narrow x) (r : G.Red x y) :
    ∃ u, Path Head y u ∧ ∀ v, Path Head u v →
      Exit x l v ∧ ∀ s, Root.Member x s → ¬ Avoid l s v := by
  obtain ⟨u,t,k⟩ := driftAfter a h r l
  refine ⟨u,t,fun v j => ?_⟩
  have m : Miss l v := fun i b p => k i b (j.trans p)
  have g : G.Red x v := r.trans (headRed (t.trans j))
  obtain ⟨b,d⟩ := exit (fun _ p => h _ (g.trans p)) m
  refine ⟨⟨b,d.imp fun _ q e => q (tr G (sym G (down G g)) e)⟩,fun s i z => ?_⟩
  obtain ⟨_,c,w⟩ := f s i v z
  exact m _ c w

theorem obstruction (n : ¬ ProtectBeta.Goal) :
    ∃ b a, let x := app (lam b) a
           Closed x ∧ Periodic x ∧ Infinite x ∧ ¬ EscapeAt x ∧
             ((∃ u, G.Red x u ∧ Closed u ∧ Recurrent G u ∧ Wide u) ∨
              (Narrow x ∧ Deep x ∧ ∃ l, Traps x l)) := by
  obtain ⟨b,a,c,p,d,f⟩ := Seal.obstruction n
  refine ⟨b,a,c,p,d,f,?_⟩
  apply Classical.or_iff_not_imp_left.mpr
  intro j
  have k : Narrow (app (lam b) a) :=
    fun u r g => j ⟨u,r,Seal.within c r,hereditary G p.recurs r,g⟩
  obtain ⟨l,h⟩ := trap k f
  exact ⟨k,deep d h.caught,l,h⟩

end FrontierResearch.Count
