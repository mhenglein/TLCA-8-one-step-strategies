import FrontierResearch.PassMember

/-! A large term in one coordinate protects an unrestricted path in the other. A path avoiding small terms needs no such buffer. -/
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

theorem boundOutside (a : Tm) (n) : ∃ L : List Tm, ∀ y, G.Red a y → y ∉ L → n ≤ size y := by
  obtain ⟨L,h⟩ := smallSet a n
  exact ⟨L,fun _ r i => Nat.le_of_not_ge (fun e => i (h _ r e))⟩

theorem above (h : ∀ y, G.Red a y → y ∉ l → n ≤ size y) (r : G.Red a b)
    (q : Avoid l b c) : High n b c := by
  induction q with
  | nil => exact .nil _
  | cons e _ ih => exact .cons ⟨e.1,h _ r e.2⟩ (ih (r.trans (.one e.1)))

theorem outerHigh (r : High n x y) (k a) : High n (fill k a x) (fill k a y) :=
  High.mapSize r _ (Seal.send (put k a)) (grows _)

theorem innerHigh (p : Slot k x) (r : High n a b) : High n (fill k a x) (fill k b x) := by
  refine High.mapSize r (fun u => fill k u x) p.inner fun u => ?_
  have := p.weight u
  have := positive x
  omega

theorem frameLarge (p : Slot k x) (h : n ≤ size x) (r : G.Red a b) :
    High n (fill k a x) (fill k b x) := by
  induction r with
  | nil => exact .nil _
  | cons e _ ih => exact .cons ⟨Ray.edge (p.inner (Ray.single e)),Nat.le_trans h (grows _ _)⟩ ih

theorem payloadLarge (p : Linear k x) (s : Often k x) (h : n ≤ size a) (r : G.Red x y) :
    High n (fill k a x) (fill k a y) := by
  induction r with
  | nil => exact .nil _
  | cons e _ ih =>
    have d := (independent p s (.nil _)).less s a
    exact .cons ⟨Ray.edge (Seal.send (put k a) (Ray.single e)),Nat.le_trans h (Nat.le_of_lt d)⟩
      (ih (p.tail (.one e)) (persist p s (.one e)))

def images (k : Nat) (l m : List Tm) : List Tm :=
  l.flatMap fun u => m.map fun b => fill k b u

theorem image {m : List Tm} (h : x ∈ l) (j : a ∈ m) : fill k a x ∈ images k l m :=
  List.mem_flatMap.mpr ⟨x,h,List.mem_map.mpr ⟨a,j,rfl⟩⟩

theorem land (h : Member x u) : G.Red x u := reaches G h.2.recurs h.1

theorem between (h : Member x u) (j : Member x v) : G.Red u v :=
  reaches G j.2.recurs (tr G (sym G h.1) j.1)

theorem eitherInfinite (p : Linear k x) (s : Often k x) (h : Infinite (fill k a x)) :
    Infinite x ∨ Infinite a := by
  by_cases e : Infinite x
  · exact .inl e
  right
  apply Classical.byContradiction
  intro f
  obtain ⟨L,i⟩ := Root.small e
  obtain ⟨M,j⟩ := Root.small f
  apply Root.large h (l := images k L M)
  intro t r
  obtain ⟨u,b,rfl,d,g⟩ := splitMember p s r
  exact image (i u d) (j b g)

end FrontierResearch.Passage
