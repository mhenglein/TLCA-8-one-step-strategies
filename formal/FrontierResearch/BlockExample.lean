import FrontierResearch.BlockCore
import FrontierResearch.BlockInfinite

/-! The exception has shrunk. The class of the bare recurrent counter
has infinitely many reducts, but exactly one periodic point. -/
namespace FrontierResearch.Block
open Beta Strategy Cofinal Protect Tail DirectedReturn
open Ray (stage Repeats targets develops)
variable {p q : Table Tm} {x y u v w z t : Tm} {k : Nat}
open Tm
open Clock (I H)
abbrev centre := app I H

theorem singleton : ClosedList [centre] := by
  constructor
  · intro u m
    rw [List.mem_singleton.mp m]
    exact List.mem_singleton.mpr rfl
  intro u m v e
  rw [List.mem_singleton.mp m] at e
  refine ⟨2,List.mem_singleton.mpr ?_⟩
  unfold centre H Clock.D Clock.R I at e
  repeat' first | rfl | cases ‹Par _ _›

theorem only {t} (e : Same G Clock.G t) (r : Periodic t) : t = centre := by
  have a : Same G Clock.G centre := down G (toPath (Clock.start 3))
  exact List.mem_singleton.mp (exhaustive singleton List.mem_cons_self (tr G (sym G a) e) r)

theorem covered (r) (x) (e : Same G Clock.G x) : ¬ Distant r x := by
  rintro ⟨u,v,h,k,s,t,d,_⟩
  exact d ((only (tr G e (down G (toPath h))) s).trans (only
    (tr G e (down G (toPath k))) t).symm)

theorem notFinite : ¬ FiniteCore (point 0) := by
  rintro ⟨l,f⟩
  have all (i : Nat) : point i ∈ l := by
    obtain ⟨h,k⟩ := infiniteCore.2 i
    exact (f _).mpr ⟨sym G (down G (toPath k)),0,h⟩
  have bound (w : List Tm) : ∃ n, ∀ i, point i ∈ w → i < n := by
    induction w with
    | nil => exact ⟨0,fun _ m => (List.not_mem_nil m).elim⟩
    | cons t w ih =>
      obtain ⟨n,h⟩ := ih
      by_cases a : ∃ j, point j = t
      · obtain ⟨j,rfl⟩ := a
        refine ⟨n+j+1,fun i m => ?_⟩
        rcases List.mem_cons.mp m with e|e
        · have := distinct e; omega
        have := h _ e; omega
      exact ⟨n,fun i m => h _ ((List.mem_cons.mp m).resolve_left fun q => a ⟨i,q⟩)⟩
  obtain ⟨n,m⟩ := bound l
  exact Nat.lt_irrefl _ (m n (all n))

theorem possible : Distant (fun _ _ => 0) (point 0) ∧ ¬ Clock.Tagged (point 0) := by
  have per (i) : Periodic (point i) := ⟨0,fixed i⟩
  have h := (per 1).recurs _ (toPath (infiniteCore.2 1).2)
  have d : point 0 ≠ point 1 := fun q => Nat.zero_ne_one (distinct q)
  refine ⟨⟨_,_,.refl _,ofPath h,per 0,per 1,d,?_⟩,
    Clock.outside ((DirectedBeta.recurrent _).mpr (per 0).recurs)⟩
  intro t a b
  exact d ((List.mem_singleton.mp a).symm.trans (List.mem_singleton.mp b))

end FrontierResearch.Block
