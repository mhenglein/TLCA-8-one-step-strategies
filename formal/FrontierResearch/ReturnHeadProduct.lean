import FrontierResearch.ReturnHeadEscape
import FrontierResearch.DetourEscape

/-! Complementary tests. In the product of two identity chains
one argument supplies infinitely many internal targets, but a fixed
weak head position still has only finitely many periodic ancestors. -/
namespace FrontierResearch.ReturnHead
open Beta Tm Cofinal Strategy Protect Block Ends Count
open Tail (G)
open Ray (stage targets develops)
open LiftHead (Walk)
variable {x y z t u v : Tm} {n i k : Nat} {l : List Tm}

open Ends.Chain (classify cutoff middle)
local infixl:70 " ⬝ " => Tm.app

theorem stable : Root.Stable (point 0) := by
  intro b r
  have p : Periodic (point 0) := ⟨0,fixed _⟩
  obtain ⟨_,e,_⟩ := Diagonal.unLam (ofPath (p.recurs _ r))
  cases e

theorem chainPath (r : Path Head (point n) t) :
    ∃ j, n ≤ j ∧ (t = point j ∨ t = middle j) := by
  apply r.snocInd (motive := fun t => ∃ j, n ≤ j ∧ (t = point j ∨ t = middle j))
    ⟨n,Nat.le_refl _,.inl rfl⟩
  rintro _ _ _ ⟨j,g,rfl|rfl⟩ e
  · have s : Head (point j) (middle j) := .root _ _
    exact ⟨j,g,.inr (e.unique s)⟩
  have s : Head (middle j) (point (j+1)) := .left (.root _ _)
  exact ⟨j+1,Nat.le.step g,.inl (e.unique s)⟩

theorem leftPath (s : Root.Stable x) (p : Path Head (x ⬝ y) t) :
    ∃ z, t = z ⬝ y ∧ Path Head x z := by
  apply p.snocInd (motive := fun t => ∃ z, t = z ⬝ y ∧ Path Head x z) ⟨x,rfl,.nil _⟩
  rintro _ _ _ ⟨z,rfl,r⟩ e
  cases e with
  | root => exact (s _ (headRed r)).elim
  | left h => exact ⟨_,rfl,r.trans (.one h)⟩

theorem productFew (t : Tm) (r : G.Red (point 0 ⬝ point 0) t) : ¬ Many t := by
  intro h
  obtain ⟨k,f⟩ := cutoff [Root.left t]
  obtain ⟨u,p,e,j⟩ := h ((List.range k).map fun n => point n ⬝ Root.right t)
  have m := tr G (down G r) (sym G (down G (headRed e)))
  obtain ⟨a,b,rfl,q,_⟩ := Root.unpair stable ⟨m,p⟩
  obtain ⟨n,rfl⟩ := classify q.1 q.2
  have s := stable.after (reaches G q.2.recurs q.1)
  obtain ⟨z,rfl,g⟩ := leftPath s e
  obtain ⟨i,d,w⟩ := chainPath g
  by_cases b : n < k
  · exact j (List.mem_map.mpr ⟨n,List.mem_range.mpr b,rfl⟩)
  obtain ⟨a,b⟩ := f i (by omega)
  rcases w with rfl|rfl
  · exact a (.head _)
  exact b (.head _)

theorem productDrift : Drifts (point 0 ⬝ point 0) := by
  apply drift
  intro l
  obtain ⟨n,h⟩ := cutoff (l.map Root.left)
  have r : Path Head (point 0 ⬝ point 0) (point n ⬝ point 0) := by
    clear h
    induction n with
    | zero => exact .nil _
    | succ n ih =>
      have e : Head (point n) (middle n) := .root _ _
      have a : Head (middle n) (point (n+1)) := .left (.root _ _)
      exact ih.trans (.cons (.left e) (.one (.left a)))
  exact ⟨_,r,Root.awayL (h _ (Nat.le_refl _)).1 _⟩

theorem productWide : Wide (point 0 ⬝ point 0) := by
  intro l
  obtain ⟨t,e,p,j⟩ := Chain.infinite (l.map Root.right)
  have r := reaches G p.recurs e
  have q := Root.pair stable (Chain.member 0) (show Root.Member (point 0) t from ⟨e,p⟩)
  exact ⟨_,pathMap _ Inner.right (ofPath r),q.2,Root.awayR j _⟩

theorem product : let x := point 0 ⬝ point 0
    Infinite x ∧ Wide x ∧ Drifts x ∧ (∀ t, G.Red x t → ¬ Many t) ∧ EscapeAt x := by
  have d : Infinite (point 0 ⬝ point 0) := by
    intro l
    obtain ⟨u,r,p,g⟩ := productWide l
    exact ⟨u,down G (insideRed r),p,g⟩
  have c := (Root.pair stable (Chain.member 0) (Chain.member 0)).2.recurs
  exact ⟨d,productWide,productDrift,productFew,escapeAt d productDrift c productFew⟩

end FrontierResearch.ReturnHead
