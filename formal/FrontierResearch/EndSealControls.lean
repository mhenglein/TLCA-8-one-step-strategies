import FrontierResearch.EndSealRoot
import FrontierResearch.EndControls

/-! The reduction may change the conversion class. Also, injectivity
on periodic terms would be false on arbitrary ancestors. -/
namespace FrontierResearch.Ends.Seal
open Beta Tm Strategy Cofinal Protect Block Diagonal
open Tail (G)
open Ray (stage develops)
open Root (Member)
variable {x y u v t a b r m : Tm} {k i j : Nat} {l : List Tm}

open Root

theorem stripPath (p : Avoid (l.map lam) (lam u) (lam v)) : Avoid l u v := by
  suffices ∀ t, Avoid (l.map lam) (lam u) t → ∃ w, t = lam w ∧ Avoid l u w by
    obtain ⟨w,e,h⟩ := this _ p
    exact (Tm.lam.inj e).symm ▸ h
  intro t r
  apply r.snocInd (motive := fun t => ∃ w, t = lam w ∧ Avoid l u w) ⟨_,rfl,.nil _⟩
  rintro _ _ _ ⟨w,rfl,q⟩ ⟨e,n⟩
  cases Ray.single e with
  | lam d => exact ⟨_,rfl,q.trans (.one ⟨Ray.edge d,fun i => n (List.mem_map.mpr ⟨_,i,rfl⟩)⟩)⟩

theorem stripEscape (x) : EscapeAt (lam x) ↔ EscapeAt x := by
  refine ⟨fun h l => ?_,underBinder⟩
  obtain ⟨s,i,p,n,d,q⟩ := h (l.map lam)
  obtain ⟨u,rfl,g⟩ := unwrap ⟨i,p⟩
  refine ⟨u,g.1,g.2,fun j => n (List.mem_map.mpr ⟨_,j,rfl⟩),d.map strip,fun t z r b => ?_⟩
  have a := wrap (show Member x t from ⟨r,b⟩)
  exact stripPath (q _ (fun j => z (List.mem_map.mpr ⟨_,j,rfl⟩)) a.1 a.2)

theorem differentClass (h : Infinite x) (d : ¬ EscapeAt x) :
    Infinite (lam x) ∧ ¬ EscapeAt (lam x) ∧ ∀ b a, ¬ Member (lam x) (app (lam b) a) := by
  refine ⟨fun l => ?_,fun c => d ((stripEscape x).mp c),fun b a q => ?_⟩
  · obtain ⟨u,r,p,n⟩ := h (l.map strip)
    have g := wrap (show Member x u from ⟨r,p⟩)
    exact ⟨_,g.1,g.2,fun j => n (List.mem_map.mpr ⟨_,j,rfl⟩)⟩
  obtain ⟨_,e,_⟩ := unwrap q
  cases e

theorem collision :
    ∃ u v m, Inert m ∧ size (var 0) < size m ∧ u ≠ v ∧ fill 0 m u = fill 0 m v ∧
      Step u (var 0) ∧ Step v (var 0) ∧ star u = star v := by
  obtain ⟨m,h,d⟩ := marker (size (var 0))
  refine ⟨app (lam (var 1)) m,app (lam (var 1)) (var 0),m,h,d,
    fun e => Nat.lt_irrefl _ (Tm.app.inj e |>.2 ▸ d),?_,.root _ _,.root _ _,rfl⟩
  change app _ (subst (put 0 m) m) = app _ m
  rw [substClosed h.closed _ (by intros; omega)]

theorem exampleRoot :
    Closed (point 0) ∧ Periodic (point 0) ∧ Infinite (point 0) ∧ EscapeAt (point 0) ∧
      EscapeAt (app (point 0) (point 0)) := by
  have stable : Stable (point 0) := by
    intro b r
    obtain ⟨_,e,_⟩ := Diagonal.unLam (ofPath ((Chain.member 0).2.recurs _ r))
    cases e
  exact ⟨(Proper.least _ _).mpr (by decide),(Chain.member 0).2,Chain.infinite,
    Chain.condition (refl G _),cross stable Chain.infinite Chain.infinite⟩

end FrontierResearch.Ends.Seal
