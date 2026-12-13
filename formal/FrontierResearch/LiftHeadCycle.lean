import FrontierResearch.LiftHeadLimit

/-! Lift around a development cycle. The endpoint of each lifted
prefix still reduces internally to the original periodic term. At the
first transition to an endpoint that misses F, a point of F witnesses
a parallel edge into the preceding prefix. -/
namespace FrontierResearch.LiftHead
open Count
open Beta Tm Cofinal Strategy
variable {x y z u v w a b t : Tm}
open Protect Block Ends
open Tail (G)
open Ray (stage develops targets)
variable {l : List Tm}

variable {k i : Nat}

def Cross (x : Tm) (l : List Tm) (s : Tm) :=
  ∃ u ∈ l, G.Red x u ∧ ∃ z, Shadow z u ∧ ¬ Miss l z ∧ Path Inner z s

theorem previous (p : Period t k) (i : Nat) : star (stage t (i+k)) = stage t i :=
  cycle p i

theorem liftCycle (p : Period t k) (r : G.Red x t)
    (f : ∀ j, Drifts (stage t j)) (a : ∀ j, ¬ Miss l (stage t j))
    (b : ¬ Cross x l t) (n : Nat) :
    ∃ j m z, n ≤ m ∧ Walk m (stage t j) z ∧ ¬ Miss l z ∧ Path Inner z t := by
  induction n with
  | zero => exact ⟨0,0,t,Nat.le_refl _,.nil _,a 0,.nil _⟩
  | succ n ih =>
    obtain ⟨j,m,z,h,w,d,e⟩ := ih
    obtain ⟨u,g⟩ := witness (f (j+k))
    rw [← previous p j] at w
    obtain ⟨v,o,q,y,s,i⟩ := longer g w
    refine ⟨_,_,_,Nat.lt_of_le_of_lt h q,y,fun c => ?_,i.trans e⟩
    obtain ⟨_,m,R,S⟩ := hitOnLift s (a _) c
    exact b ⟨_,m,r.trans ((develops t _).trans R),z,S,d,e⟩

theorem crossing (p : Period t k) (r : G.Red x t)
    (f : ∀ j, Drifts (stage t j)) (a : ∀ j, ¬ Miss l (stage t j)) :
    Cross x l t := by
  apply Classical.byContradiction
  intro b
  let phases := (List.range (k+1)).map (stage t)
  have u : ∀ v ∈ phases, Drifts v := by
    intro v m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact f i
  obtain ⟨n,g⟩ := limitList phases u l
  obtain ⟨j,m,z,h,w,d,_⟩ := liftCycle p r f a b n
  obtain ⟨i,c,e⟩ := hit p j
  exact d (g _ (List.mem_map.mpr ⟨i,c,e.symm⟩) m z h w)

end FrontierResearch.LiftHead
