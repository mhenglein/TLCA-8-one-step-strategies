import FrontierResearch.TransientClose

/-! Membership in the pulled-back list asks only for a return time
and acceptance of the resulting closed term. -/
namespace FrontierResearch.Transient
open Beta Tm Strategy Cofinal Protect Block Eff Ends Ends.Seal
open Diagonal (ClosedAt Closed size)
open Ends.Root (Member)
open Tail (G)
open Ray (stage develops)
open Proper (need least)

variable {x y z u v t w m : Tm} {k n i j r : Nat}

open Names (root Roots Initial)
open Anchors (Unique Listed)
variable {A : Tm → Prop}

def ClosedInitial (A : Tm → Prop) :=
  ∀ x, Closed x → Periodic x → root x = true → Infinite x → ¬ EscapeAt x → Listed A x

def Pull (A : Tm → Prop) (t : Tm) :=
  root t = true ∧ ∃ r, Period t r ∧ A (close r (need t) t)

theorem roots : Roots (Pull A) := by
  rintro t ⟨b,r,p,_⟩
  exact ⟨⟨r,p⟩,b⟩

theorem unique (c : Unique A) : Unique (Pull A) := by
  rintro x y p q ⟨_,r,f,a⟩ ⟨_,i,g,b⟩ e
  have d := equivalent f ((least x (need x)).mpr (Nat.le_refl _)) g e
  rw [← equalNeed p ⟨e,q⟩] at b
  exact d.2 (c _ _ ⟨r,periodClose f _⟩ ⟨i,periodClose g _⟩ a b d.1)

theorem hits (a : Roots A) (b : ClosedInitial A) : Initial (Pull A) := by
  rintro x ⟨r,p⟩ d f h
  have c := (least x (need x)).mpr (Nat.le_refl _)
  obtain ⟨i,n⟩ := transfers p c f h
  obtain ⟨y,e,q,w⟩ := b _ (scope c r) ⟨r,periodClose p _⟩ ((rootClose _ _ _).trans d) i n
  obtain ⟨t,m,g⟩ := onto p c (show Member _ y from ⟨e,q⟩)
  obtain ⟨j,k⟩ := m.2
  have same := equalNeed ⟨r,p⟩ m
  have z := g j k
  refine ⟨t,m.1,m.2,?_,j,k,?_⟩
  · rw [← rootClose j (need x),z]
    exact (a y w).2
  rwa [← same,z]

def Restrict (A : Tm → Prop) (t : Tm) := need t = 0 ∧ A t

theorem restrictHits (b : Initial A) : ClosedInitial (Restrict A) := by
  intro x c p r i n
  obtain ⟨t,e,q,h⟩ := b _ p r i n
  have d := (least _ 0).mp c
  rw [equalNeed p ⟨e,q⟩] at d
  exact ⟨t,e,q,Nat.eq_zero_of_le_zero d,h⟩

end FrontierResearch.Transient
