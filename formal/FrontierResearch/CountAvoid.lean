import FrontierResearch.CountFactor
import FrontierResearch.EndSealRoot

/-! Only two kinds of obstruction to avoidance survive weak head
factorization. Neither alternative is asserted to suffice for a failure. -/
namespace FrontierResearch.Count
open Beta Tm Cofinal Strategy
variable {x y z u v w a b t : Tm}
open Protect Block Ends
open Tail (G)
open Ray (stage develops targets)
variable {l : List Tm}

def Miss (l : List Tm) (x : Tm) := ∀ u ∈ l, ¬ Path Head x u
def Far (l : List Tm) (x t : Tm) := ∀ u ∈ l, G.Red x u → ¬ Path Inner u t

def Wide (x : Tm) := ∀ l : List Tm, ∃ t, Path Inner x t ∧ Periodic t ∧ t ∉ l

def Caught (x : Tm) := ∃ l : List Tm, ∀ t, Root.Member x t → ∃ u ∈ l, Path Head t u

theorem headAvoid (h : Miss l x) (r : Path Head x y) : Avoid l x y := by
  induction r with
  | nil => exact .nil _
  | cons e _ ih =>
    exact .cons ⟨Ray.edge e.step,fun a => h _ a (.nil _)⟩
      (ih (fun u m p => h u m (.cons e p)))

theorem innerAvoid (f : Far l z y) (a : G.Red z x) (r : Path Inner x y) : Avoid l x y := by
  induction r with
  | nil => exact .nil _
  | cons e p ih =>
    exact .cons ⟨Ray.edge e.step,fun b => f _ b a (.cons e p)⟩ (ih f (a.trans (.one (Ray.edge e.step))))

theorem bridge (h : Miss l x) (f : Far l x y) (r : G.Red x y) : Avoid l x y := by
  obtain ⟨t,k,p⟩ := standard r
  exact (headAvoid h k).trans (innerAvoid f (k.map fun _ _ e => Ray.edge e.step) p)

theorem narrow (h : ¬ Wide u) : Almost (fun t => Periodic t → ¬ Path Inner u t) := by
  apply Classical.byContradiction
  intro none
  apply h
  intro l
  apply Classical.byContradiction
  intro q
  exact none ⟨l,fun t m b r => q ⟨t,r,b,m⟩⟩

theorem insideRed (r : Path Inner x y) : G.Red x y :=
  r.map fun _ _ e => Ray.edge e.step

theorem headRed (r : Path Head x y) : G.Red x y :=
  r.map fun _ _ e => Ray.edge e.step

theorem far (h : ∀ u, G.Red x u → ¬ Wide u) (l : List Tm) :
    Almost (fun t => Periodic t → Far l x t) := by
  have j : Almost (fun t => ∀ u ∈ l, G.Red x u → Periodic t → ¬ Path Inner u t) := by
    apply Almost.all (P := fun u t => G.Red x u → Periodic t → ¬ Path Inner u t)
    intro u _
    by_cases k : G.Red x u
    · exact (narrow (h _ k)).imp fun _ e _ => e
    exact ⟨[],fun _ _ b => (k b).elim⟩
  exact j.imp fun _ e p u d r => e u d r p

theorem exit (h : ∀ u, G.Red x u → ¬ Wide u) (g : Miss l x) : Exit x l x :=
  ⟨fun j => g _ j (.nil _),(far h l).imp fun _ e i p => bridge g (e p) (reaches G p.recurs i)⟩

theorem escape (h : ∀ u, G.Red x u → ¬ Wide u) (a : ¬ Caught x) : EscapeAt x := by
  intro l
  have m : ∃ s, Root.Member x s ∧ Miss l s := by
    apply Classical.byContradiction
    intro n
    apply a
    refine ⟨l,fun t b => ?_⟩
    apply Classical.byContradiction
    exact fun e => n ⟨t,b,fun u d r => e ⟨u,d,r⟩⟩
  obtain ⟨s,b,g⟩ := m
  obtain ⟨j,k⟩ := exit (fun u r => h u ((reaches G b.2.recurs b.1).trans r)) g
  exact ⟨_,b.1,b.2,j,k.imp fun _ e i => e (tr G (sym G b.1) i)⟩

theorem alternative (n : ¬ EscapeAt x) :
    (∃ u, G.Red x u ∧ Wide u) ∨ Caught x := by
  apply Classical.or_iff_not_imp_left.mpr
  intro b
  exact Classical.byContradiction fun k => n (escape (fun u e j => b ⟨u,e,j⟩) k)

end FrontierResearch.Count
