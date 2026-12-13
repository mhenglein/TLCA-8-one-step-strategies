import FrontierResearch.ReturnHeadPath

/-! When a recurrent head path runs without repetition, periodic
targets whose phases miss the same finite set can be joined outside
the deletion. The start needs only one clear head path. -/
namespace FrontierResearch.ReturnHead
open Beta Tm Cofinal Strategy Protect Block Ends Count
open Tail (G)
open Ray (stage targets develops)
open LiftHead (Walk)
variable {x y z t u v : Tm} {n i k : Nat} {l : List Tm}

theorem length (r : Path Head x y) : ∃ n, Walk n x y := by
  induction r with
  | nil => exact ⟨0,.nil _⟩
  | cons e _ ih =>
    obtain ⟨n,p⟩ := ih
    exact ⟨_,.cons e p⟩

theorem returns (p : Periodic t) (h : Clear l t) (r : Path Head t z) : Avoid l z t := by
  obtain ⟨n,w⟩ := length r
  obtain ⟨k,a⟩ := p
  exact back (i := 0) a h w

theorem access (s : Miss l x) (r : G.Red x t) (d : Drifts t)
    (p : Periodic t) (h : Clear l t) : Avoid l x t := by
  obtain ⟨y,u,v⟩ := (transport r d).2 l t (.nil _)
  obtain ⟨z,j,k⟩ := v y (.nil _)
  exact (headAvoid s u).trans (k.trans (returns p h j))

theorem misses (h : Clear l t) : Miss l t :=
  fun v m q => h 0 v (List.mem_flatMap.mpr ⟨_,m,Ray.finite (par_refl _)⟩) q

theorem escape (d : Infinite x) (r : Drifts x) (c : DirectedReturn.Recurrent G x)
    (a : ∀ l, Most x (Clear l)) : EscapeAt x := by
  intro l
  obtain ⟨m,f⟩ := a l
  obtain ⟨s,i,p,b⟩ := d m
  have j := misses (f s b i p)
  refine ⟨s,i,p,fun g => j _ g (.nil _),m,?_⟩
  intro t k e q
  have z := reaches G q.recurs (tr G (sym G i) e)
  have u := (transport (reaches G c (sym G e)) r).1
  exact access j z u q (f t k e q)

def Many (f : Tm) : Prop :=
  ∀ a : List Tm, ∃ t, Periodic t ∧ Path Head t f ∧ t ∉ a

theorem few (b : ¬ Many v) :
    Almost (fun t => Periodic t → ¬ Path Head t v) := by
  apply Classical.byContradiction
  intro h
  apply b
  intro l
  apply Classical.byContradiction
  intro k
  exact h ⟨l,fun t m p r => k ⟨t,p,r,m⟩⟩

theorem scarce (b : ∀ v, G.Red x v → ¬ Many v) (l : List Tm) :
    Most x (Miss l) := by
  have u : Almost (fun t => ∀ v ∈ l, G.Red x v → Periodic t → ¬ Path Head t v) := by
    apply Almost.all (P := fun v t => G.Red x v → Periodic t → ¬ Path Head t v)
    intro v _
    by_cases e : G.Red x v
    · exact (few (b v e)).imp fun _ h _ => h
    exact ⟨[],fun _ _ a => (e a).elim⟩
  exact u.imp fun _ h i p v m r =>
    h v m ((reaches G p.recurs i).trans (headRed r)) p r

theorem clearMost (b : ∀ v, G.Red x v → ¬ Many v) (l : List Tm) :
    Most x (Clear l) := by
  obtain ⟨m,f⟩ := scarce b (l.flatMap targets)
  have u : Almost (fun t => ∀ v ∈ m, Periodic t → ¬ Phase.Around t v) :=
    Almost.all (P := fun v t => Periodic t → ¬ Phase.Around t v) fun v _ => avoidsPhase v
  apply u.imp
  intro t j i p k
  obtain ⟨n,q⟩ := p
  exact f _ (fun h => j _ h ⟨n,q⟩ ⟨k,rfl⟩)
    (tr G i (down G (develops t k))) ⟨n,Phase.shift q k⟩

theorem escapeAt (d : Infinite x) (r : Drifts x) (c : DirectedReturn.Recurrent G x)
    (b : ∀ v, G.Red x v → ¬ Many v) : EscapeAt x :=
  escape d r c (clearMost b)

end FrontierResearch.ReturnHead
