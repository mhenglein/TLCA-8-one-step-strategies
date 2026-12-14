import FrontierResearch.NamesControls

/-! A finite sibling cannot simply be omitted from the constructor rule. -/
namespace FrontierResearch.Names
open Beta Tm Strategy Cofinal Protect Block Eff Anchors
open Tail (G dev)
open Ray (stage targets develops)
open Ends (Infinite EscapeAt)
open Ends.Root (Member Stable)

variable {x y z u v t g f b : Tm} {A : Tm → Prop} {l m : List Tm} {i j : Nat}

open Ends (Avoid)
open Ends.Root (pair unpair right awayR)
open Controls (omega)

theorem loopOnly (r : G.Red omega u) : u = omega := by
  apply r.snocInd (motive := fun t => t = omega) rfl
  rintro a b _ rfl e
  exact List.mem_singleton.mp (show b ∈ [omega] from (mem_steps_iff_step _ _).mpr (Ray.single e))

theorem loopMember : Member omega omega := ⟨refl G _,0,rfl⟩

theorem loopStable : Stable omega := stable loopMember.2 rfl

theorem unwrapLoop (s : Member (app omega x) y) : ∃ u, y = app omega u ∧ Member x u := by
  obtain ⟨g,v,rfl,b,c⟩ := unpair loopStable s
  rw [loopOnly (reaches G b.2.recurs b.1)]
  exact ⟨v,rfl,c⟩

theorem projectLoop (r : Avoid (l.map (app omega)) (app omega x) (app omega y)) :
    Avoid l x y := by
  suffices ∀ t, Avoid (l.map (app omega)) (app omega x) t →
      ∃ u, t = app omega u ∧ Avoid l x u by
    obtain ⟨u,e,h⟩ := this _ r
    exact (Tm.app.inj e).2.symm ▸ h
  intro t p
  apply p.snocInd (motive := fun t => ∃ u, t = app omega u ∧ Avoid l x u) ⟨x,rfl,.nil _⟩
  rintro _ _ _ ⟨u,rfl,h⟩ ⟨b,n⟩
  cases Ray.single b with
  | appLeft j => exact ⟨_,congrArg (app · u) (loopOnly (.one (Ray.edge j))),h⟩
  | appRight j =>
    exact ⟨_,rfl,h.trans (.one ⟨Ray.edge j,fun k => n (List.mem_map.mpr ⟨u,k,rfl⟩)⟩)⟩

theorem necessary (a : Roots A) (d : ¬ A omega) (i : Infinite x) (n : ¬ EscapeAt x) :
    Infinite (app omega x) ∧ ¬ EscapeAt (app omega x) ∧ ¬ Listed (Named A) (app omega x) := by
  refine ⟨fun l => ?_, fun c => n (fun l => ?_),?_⟩
  · obtain ⟨t,s,p,k⟩ := i (l.map right)
    have h := pair loopStable loopMember (show Member x t from ⟨s,p⟩)
    exact ⟨_,h.1,h.2,awayR k _⟩
  · obtain ⟨s,e,p,r,m,j⟩ := c (l.map (app omega))
    obtain ⟨u,rfl,b⟩ := unwrapLoop ⟨e,p⟩
    refine ⟨u,b.1,b.2,fun k => r (List.mem_map.mpr ⟨u,k,rfl⟩),m.map right,fun t k f g => ?_⟩
    have h := pair loopStable loopMember (show Member x t from ⟨f,g⟩)
    exact projectLoop (j _ (awayR k _) h.1 h.2)
  rintro ⟨t,s,p,h⟩
  obtain ⟨u,rfl,_⟩ := unwrapLoop ⟨s,p⟩
  cases h with
  | redex _ h => exact Bool.noConfusion ((a _ h).2.symm.trans (show root (app omega u) = false from rfl))
  | product _ j _ => exact d (onlyRoot a rfl (refl G _) loopMember.2 j)

end FrontierResearch.Names
