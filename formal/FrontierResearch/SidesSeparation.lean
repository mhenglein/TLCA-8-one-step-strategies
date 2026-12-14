import FrontierResearch.SidesChoice

/-! For separated active origins with matching components, the same
side is confined to the deletion at every reachable match. -/
namespace FrontierResearch.Sides
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open Ray (stage develops targets)
open Ends.Root (Member left right Box)
open Context (Span ClearCycle spread)
open Origins (Active Round)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v w a b t f g r s : Tm} {n m i j : Nat} {l : List Tm}

def Joint (x : Tm) (l : List Tm) (z w : Tm) :=
  ∃ t, Member x t ∧ t ∉ l ∧ Avoid l t z ∧ Avoid l t w

theorem Joint.symm (p : Joint x l z w) : Joint x l w z := by
  obtain ⟨t,h,i,a,b⟩ := p
  exact ⟨t,h,i,b,a⟩

theorem common (h : Active x l z) (p : Avoid l z w) : Joint x l z w := by
  obtain ⟨t,d,i,a⟩ := h.from
  exact ⟨t,d,i,a,a.trans p⟩

theorem crossing {side : Tm → Tm} (h : Active x l (f ⬝ a))
    (i : Same G f g) (j : Same G a b) (o : Often l f a side) (p : Works l g b side) :
    Joint x l (f ⬝ a) (g ⬝ b) := by
  obtain ⟨n,_,u,v,d,e,c,k,_⟩ := o 0
  have a₁ := tr G (sym G (down G (d.trans (develops u n)))) i
  have b₁ := tr G (sym G (down G (e.trans (develops v n)))) j
  exact common h (k.trans (p _ _ a₁ b₁ c))

def Confined (l : List Tm) (f a : Tm) (side : Tm → Tm) :=
  ∀ u v, Same G u f → Same G v a → Avoid l (f ⬝ a) (u ⬝ v) → side (u ⬝ v) ∈ l.map side

theorem confines {side : Tm → Tm} (h : Active x l (f ⬝ a))
    (i : Same G f g) (j : Same G a b) (c : ¬ Joint x l (f ⬝ a) (g ⬝ b))
    (p : Works l g b side) : Confined l f a side := by
  intro u v d e k
  exact Classical.byContradiction fun r =>
    c (common h (k.trans (p _ _ (tr G d i) (tr G e j) r)))

theorem separated (h : Active x l (f ⬝ a)) (q : Active x l (g ⬝ b))
    (i : Same G f g) (j : Same G a b) (c : ¬ Joint x l (f ⬝ a) (g ⬝ b)) :
    (Confined l f a left ∧ Confined l g b left) ∨
    (Confined l f a right ∧ Confined l g b right) := by
  have k : ¬ Joint x l (g ⬝ b) (f ⬝ a) := fun e => c e.symm
  rcases frequent h with z|z <;> rcases frequent q with w|w
  · exact .inr ⟨confines h i j c (fromRight w),
      confines q (sym G i) (sym G j) k (fromRight z)⟩
  · exact (c (crossing h i j z (fromLeft w))).elim
  · exact (c (crossing h i j z (fromRight w))).elim
  exact .inl ⟨confines h i j c (fromLeft w),
    confines q (sym G i) (sym G j) k (fromLeft z)⟩

theorem matching (h : Active x l (f ⬝ a))
    (i : Same G u f) (j : Same G v a) (a₁ : u ∉ l.map left) (b₁ : v ∉ l.map right) :
    Avoid l (u ⬝ v) (f ⬝ a) := by
  rcases oneSide h with p|p
  · exact p u v i j a₁
  exact p u v i j b₁

end FrontierResearch.Sides
