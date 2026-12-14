import FrontierResearch.TrapExpose

/-! Uniform access from sufficiently large weak head trajectories in a least failure. There is no nonrepetition hypothesis. -/
namespace FrontierResearch.Trap
open Beta Tm Cofinal Strategy Protect Block Ends Count Context Passage
open Diagonal (size ClosedAt Closed)
open Tail (G)
open Ray (stage develops targets)
open Marker
variable {l : List Tm} {F J : Tm → Tm} {r h : Nat} {s : Tm}
open Seal (fill put binder unchanged)
open Root (Member)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b f g t : Tm} {k i j n m o : Nat}

open DirectedReturn

theorem test (p : Member x t) (c : ClearCycle (exceptions l o n) t) (b : i ≤ n) :
    Target l x i t := by
  refine ⟨p,keep c,fun j v => c j (List.mem_append.mpr (.inr ?_))⟩
  apply List.mem_flatMap.mpr
  refine ⟨stage t j,List.mem_append.mpr (.inr ?_),Phase.center _ _⟩
  obtain ⟨w,r,g⟩ := List.mem_flatMap.mp v
  exact List.mem_flatMap.mpr ⟨w,r,Phase.grow b g⟩

theorem access (p : Minimal x) (l : List Tm) :
    ∃ n, Most x (fun t => ∀ u, G.Red x u → Tall n u → Avoid l u t) := by
  let k := Proper.need x
  have c := (Proper.least x k).mpr (Nat.le_refl _)
  obtain ⟨n,b⟩ := free (goodFor (force p l) k k id id 0 Frame.start Frame.start fun z => Span.nil z)
  refine ⟨n,(clearMost (exceptions l k n)).imp ?_⟩
  intro t g e a u r h
  have q := reaches G a.recurs e
  have v := reaches G a.recurs (tr G (sym G (down G r)) e)
  apply Classical.byContradiction
  intro f
  have z := g a
  have w : Remote l u t n := remotePhase a (Seal.within c q) z f 0
  exact b u u t ⟨Seal.within c r,h.self,w.size,v,.nil _,h,w,fun _ i => test ⟨e,a⟩ z i⟩

/-- A single size threshold works for all ordinary paths outside
the original finite set, including paths through nonperiodic terms. -/
theorem low (p : Minimal x) :
    ∃ l : List Tm, ∃ n, ∀ s, Member x s → ∀ u, Avoid l s u → ¬ Tall n u := by
  apply Classical.byContradiction
  intro d
  apply p.fails.2
  intro l
  obtain ⟨n,b⟩ := access p l
  obtain ⟨i,a⟩ := limit l
  apply Classical.byContradiction
  intro f
  refine d ⟨l,n+i,fun s h u r g => ?_⟩
  have q : G.Red x u := (reaches G h.2.recurs h.1).trans (r.map fun _ _ e => e.1)
  have t : s ∉ l := by
    cases r with
    | nil => intro w; have := a _ w; have := g.self; omega
    | cons e _ => exact e.2
  exact f ⟨s,h.1,h.2,t,b.imp fun _ j e z =>
    r.trans (j e z u q (fun _ w => Nat.le_trans (Nat.le_add_right _ _) (g _ w)))⟩

end FrontierResearch.Trap
