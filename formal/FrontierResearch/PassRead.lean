import FrontierResearch.PassCycle

/-! Projection from either phase of the cycle. The argument of the second phase sits under a binder. -/
namespace FrontierResearch.Passage
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b c f g t : Tm} {n m k i j : Nat}
open Diagonal (size ClosedAt Closed)
open Seal (put fill binder unchanged)
open Ray (stage develops)
open Root (Member)
variable {l : List Tm}

namespace Cycle

def read : Tm → Tm
  | app (app _ a) _ => a
  | app (lam (app (app _ a) _)) _ => subst (betaSub (var 0)) a
  | x => x

theorem readback (h : G.Red first x) (a) : read (fill 0 a x) = a := by
  rcases two h with rfl|rfl
  · rfl
  exact Numerals.betaSubShift a (var 0)

def doubled (l : List Tm) := images 0 [first,second] l

theorem covers (h : G.Red first x) (j : a ∈ l) : fill 0 a x ∈ doubled l :=
  image (by simpa using two h) j

theorem project (h : G.Red first x) (r : Avoid (doubled l) (fill 0 a x) y) :
    Avoid l a (read y) := by
  suffices ∃ u b, y = fill 0 b u ∧ G.Red first u ∧ Avoid l a b by
    obtain ⟨_,_,rfl,i,j⟩ := this
    rw [readback i]
    exact j
  apply r.snocInd (motive := fun z =>
    ∃ u b, z = fill 0 b u ∧ G.Red first u ∧ Avoid l a b) ⟨_,_,rfl,h,.nil _⟩
  rintro _ _ _ ⟨u,b,rfl,i,j⟩ e
  rcases separate (.inl (independent linear often i)) (Ray.single e.1) with ⟨_,d,rfl⟩|⟨_,d,rfl⟩
  · exact ⟨_,_,rfl,i.trans (.one (Ray.edge d)),j⟩
  exact ⟨_,_,rfl,i,j.trans (.one ⟨Ray.edge d,fun m => e.2 (covers i m)⟩)⟩

theorem transfer (a) : EscapeAt (fill 0 a first) ↔ EscapeAt a := by
  refine ⟨fun e l => ?_,finiteFrame linear often period.1 finite⟩
  obtain ⟨t,h,d,m,L,f⟩ := e (doubled l)
  obtain ⟨u,b,rfl,i,j⟩ := splitMember linear often (a := a) (t := t) ⟨h,d⟩
  refine ⟨b,j.1,j.2,fun h => m (covers (land i) h),L.map read,fun v n g r => ?_⟩
  have q := combine linear often period.1 (show Member a v from ⟨g,r⟩)
  have s := readback (.nil first) v
  have o := f _ (fun h => n (List.mem_map.mpr ⟨_,h,s⟩)) q.1 q.2
  rw [← s]
  exact project (land i) o

theorem unbounded (a) : Infinite (fill 0 a first) ↔ Infinite a := by
  refine ⟨fun h => (eitherInfinite linear often h).resolve_left finite,fun h L => ?_⟩
  obtain ⟨v,g,r,n⟩ := h (L.map read)
  have q := combine linear often period.1 (show Member a v from ⟨g,r⟩)
  exact ⟨_,q.1,q.2,fun b => n (List.mem_map.mpr ⟨_,b,readback (.nil first) v⟩)⟩


end Cycle

end FrontierResearch.Passage
