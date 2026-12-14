import FrontierResearch.TrapBlock

/-! Fix one test path before choosing the level for a failed bound. Its length need not be bounded over all reducts. -/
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

theorem carry (e : Bad l (Target l x) k F J) (c : Frame o h k F)
    (d : Along r F J) (a : G.Red (F (var k)) y) :
    ∃ K m, Trail F K m ∧ One o y K := by
  apply a.snocInd (motive := fun z => ∃ K m, Trail F K m ∧ One o z K)
    ⟨F,0,fun _ => ⟨.nil _,.nil _⟩,c.one⟩
  rintro _ _ _ ⟨K,m,g,t⟩ b
  obtain ⟨_,j,p⟩ := next t g (Ray.single b)
  exact ⟨_,_,j,retain e d j p⟩

theorem linear (e : Bad l (Target l x) k F J) (c : Frame o h k F)
    (d : Along r F J) : Linear o (F (var k)) := by
  intro y a
  obtain ⟨_,_,_,p⟩ := carry e c d a
  exact ⟨_,p⟩

theorem finite (e : Bad l (Target l x) k F J) (c : Frame o h k F)
    (d : Along r F J) : FiniteBelow (F (var k)) := by
  obtain ⟨i,t⟩ := limit l
  refine ⟨terms (o+1) i,fun y a => ?_⟩
  obtain ⟨_,_,q,p⟩ := carry e c d a
  obtain ⟨_,g⟩ := measured (show Once o y from ⟨_,p⟩)
  exact bounded g.scope (Nat.le_of_lt (small e d q p t))

theorem force (p : Minimal x) (l : List Tm) : Forces l (Target l x) := by
  intro o h k F J r e c g d
  obtain ⟨s,u,v,w⟩ := e 0
  have m := (w.test 0 (Nat.le_refl _)).1
  have j := (down G (d v).red)
  exact exposes p (linear e c d) (finite e c d) (c.one.cover (Nat.zero_le (size v)))
    (tr G j (sym G m.1))

end FrontierResearch.Trap
