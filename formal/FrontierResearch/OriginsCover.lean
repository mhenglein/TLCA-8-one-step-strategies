import FrontierResearch.OriginsLoop

/-! One finite list suffices for almost every periodic target. Each
entry used for a target is on an avoiding weak head prefix from a
phase and has an avoiding internal path back to that target. -/
namespace FrontierResearch.Origins
open Beta Tm Cofinal Strategy Protect Block Ends Count
open Tail (G)
open Ray (stage develops targets)
open Root (Member)
open LiftHead (Walk Shadow Watched)
open Context (ClearCycle)
variable {x y z u v w a b t f g : Tm} {n m k i j : Nat} {l d : List Tm}

theorem prior (v : Tm) (l : List Tm) :
    ∃ s : List Tm, ∀ z, Path Head v z → ¬ Miss l z → z ∈ s := by
  by_cases h : Unbounded v
  · exact LiftHead.prior (drift h) l
  apply Classical.byContradiction
  intro no
  apply h
  intro m
  apply Classical.byContradiction
  intro b
  exact no ⟨m,fun z q _ => Classical.byContradiction fun i => b ⟨_,q,i⟩⟩

theorem finite (l : List Tm) :
    ∃ s : List Tm, ∀ z, Seen l z → ¬ Miss l z → z ∈ s := by
  have p (v) : ∃ s : List Tm, ∀ z, Path Head v z ∧ ¬ Miss l z → z ∈ s := by
    obtain ⟨m,h⟩ := prior v l
    exact ⟨m,fun _ r => h _ r.1 r.2⟩
  obtain ⟨s,b⟩ := Context.gather (l.flatMap targets) _ p
  refine ⟨s,?_⟩
  rintro z ⟨u,m,v,e,r⟩ h
  exact b v (List.mem_flatMap.mpr ⟨u,m,Ray.finite e⟩) z ⟨r,h⟩

/-- Return paths include their endpoints. The phase belongs to
the same development cycle as the periodic target. -/
def Round (d : List Tm) (z t : Tm) :=
  z ∉ d ∧ t ∉ d ∧ Within d z t ∧
    ∃ j, Avoid d t (stage t j) ∧ Along d (stage t j) z

theorem Round.toTarget (p : Round d z t) : Avoid d z t :=
  p.2.2.1.map fun _ _ e => ⟨Ray.edge e.1.step,e.2⟩

theorem Round.toOrigin (p : Round d z t) : Avoid d t z := by
  obtain ⟨j,h,a⟩ := p.2.2.2
  exact h.trans (a.map fun _ _ e => ⟨Ray.edge e.1.step,e.2⟩)

theorem Loop.round (r : Loop d l t j m z) (g : ClearCycle (region d l) t) :
    Round d z t := by
  have c : ClearCycle (d.flatMap targets) t := fun i => narrow (g i)
  exact ⟨out (narrow (r.safe m (Nat.le_refl _) _ r.walk)),out (c 0),r.back,j,
    toPhase c j,(along r.walk r.safe).map fun _ _ e => ⟨e.1,out (narrow e.2)⟩⟩

theorem cover (c : Caught x) (d : List Tm) :
    ∃ s : List Tm, Most x (fun t => ∃ z ∈ s, Round d z t) := by
  obtain ⟨l,h⟩ := c
  obtain ⟨s,b⟩ := finite (region d l)
  refine ⟨s,(Context.clearMost (region d l)).imp ?_⟩
  intro t g e a
  obtain ⟨k,p⟩ := a
  have r : Member x t := ⟨e,k,p⟩
  have q := g r.2
  obtain ⟨j,m,z,o,i⟩ := found p r h q
  obtain ⟨v,w,d'⟩ := enlarge h d _ (Seal.phaseMember r j)
  exact ⟨z,b _ i (pending (along o.walk o.safe) fun u => u v w d'),o.round q⟩

end FrontierResearch.Origins
