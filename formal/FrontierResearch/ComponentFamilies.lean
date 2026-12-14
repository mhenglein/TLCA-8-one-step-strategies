import FrontierResearch.ComponentHits

/-! The confined projection contains every recurrent member of its component
class. The opposite side supplies an infinite family. -/
namespace FrontierResearch.Component
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open DirectedReturn (Recurrent hereditary)
open Sides (Works Joint Confined catchUp common changeLeft changeRight)
open Ray (stage develops targets)
open Ends.Root (Member left right Box)
open Context (Span ClearCycle spread)
open Origins (Active Round)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v w a b t f g r s : Tm} {n m i j : Nat} {l : List Tm}

/-- An infinite subset of a single recurrent component outside the deletion. -/
def Family (l : List Tm) (f : Tm) (A : Tm → Prop) :=
  (∀ u, A u → Same G u f ∧ Recurrent G u ∧ u ∉ l) ∧
  ∀ d : List Tm, ∃ u, u ∉ d ∧ A u

def Divided (l : List Tm) (f : Tm) :=
  ∃ A B, Family l f A ∧ Family l f B ∧
    ∀ u v, A u → B v → (¬ Avoid l u v) ∧ (¬ Avoid l v u)

def Enclosed (l : List Tm) (f : Tm) :=
  (∃ u, Same G u f ∧ Recurrent G u) ∧
    ∀ u, Same G u f → Recurrent G u → u ∈ l

def First (l : List Tm) (f a u : Tm) :=
  u ∉ l.map left ∧ ∃ v, Both l f a u v

def Second (l : List Tm) (f a v : Tm) :=
  v ∉ l.map right ∧ ∃ u, Both l f a u v

theorem first (h : Active x l (f ⬝ a))
    (i : Hit (l.map left) f) (j : Hit (l.map right) a) (c : Confined l f a right) :
    Family (l.map left) f (First l f a) ∧ Enclosed (l.map right) a := by
  have manyLeft (d : List Tm) : ∃ u, u ∉ d ∧ First l f a u := by
    obtain ⟨u,v,o,k⟩ := many h i j (Box (l.map left ++ d) (l.map right))
    have b : v ∈ l.map right := c u v k.leftMatch k.rightMatch k.trip.1
    have miss : u ∉ l.map left ++ d := fun p => o (Root.box p b)
    exact ⟨u,fun p => miss (List.mem_append.mpr (.inr p)),
      fun p => miss (List.mem_append.mpr (.inl p)),v,k⟩
  refine ⟨⟨?_,manyLeft⟩,?_⟩
  · rintro u ⟨e,v,k⟩
    exact ⟨k.leftMatch,k.leftRecurrent,e⟩
  obtain ⟨u,_,e,v,k⟩ := manyLeft []
  refine ⟨⟨v,k.rightMatch,k.rightRecurrent⟩,fun y t r => ?_⟩
  have p := reaches G r (tr G k.rightMatch (sym G t))
  exact c u y k.leftMatch t (k.trip.1.trans (changeRight e p))

theorem second (h : Active x l (f ⬝ a))
    (i : Hit (l.map left) f) (j : Hit (l.map right) a) (c : Confined l f a left) :
    Family (l.map right) a (Second l f a) ∧ Enclosed (l.map left) f := by
  have manyRight (d : List Tm) : ∃ v, v ∉ d ∧ Second l f a v := by
    obtain ⟨u,v,o,k⟩ := many h i j (Box (l.map left) (l.map right ++ d))
    have b : u ∈ l.map left := c u v k.leftMatch k.rightMatch k.trip.1
    have miss : v ∉ l.map right ++ d := fun p => o (Root.box b p)
    exact ⟨v,fun p => miss (List.mem_append.mpr (.inr p)),
      fun p => miss (List.mem_append.mpr (.inl p)),u,k⟩
  refine ⟨⟨?_,manyRight⟩,?_⟩
  · rintro v ⟨e,u,k⟩
    exact ⟨k.rightMatch,k.rightRecurrent,e⟩
  obtain ⟨v,_,e,u,k⟩ := manyRight []
  refine ⟨⟨u,k.leftMatch,k.leftRecurrent⟩,fun y t r => ?_⟩
  have p := reaches G r (tr G k.leftMatch (sym G t))
  exact c y v t k.rightMatch (k.trip.1.trans (changeLeft e p))

end FrontierResearch.Component
