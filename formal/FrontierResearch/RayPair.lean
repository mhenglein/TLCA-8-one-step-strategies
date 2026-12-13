import FrontierResearch.RayResult

/-! The repeating case includes a genuine pair of recurrent proper
forks outside the tagged classes. This does not assert failed meetings. -/
namespace FrontierResearch.Ray
open Beta Tm Strategy Cofinal Strict DirectedBeta Enumeration Diagonal
open Clock (I H)

theorem examplePair :
    Proper.Pair H (app I H) ∧ Converts H (app I H) ∧ Repeats H ∧
      ¬ Clock.Tagged H ∧ star (app I H) = app I H := by
  have cl : Closed H := by simp [Closed,ClosedAt,Clock.H,Clock.I,Clock.D,Clock.R]
  have r := Proper.inherits Clock.recurrent (Clock.start 1)
  have s := Proper.inherits Clock.recurrent (Clock.start 3)
  have h : Proper.Fork H :=
    ⟨app I Clock.G,Clock.J,⟨Clock.advance 1,by decide⟩,⟨Clock.inside,by decide⟩,by decide⟩
  have t : Proper.Fork (app I H) :=
    ⟨H,app I Clock.J,⟨.root _ _,by decide⟩,⟨.appRight Clock.inside,by decide⟩,by decide⟩
  exact ⟨⟨cl,⟨Nat.zero_lt_succ _,cl⟩,r,s,h,t,by decide⟩,
    graph.reverse (converted (.tail (.refl _) (.root _ _))),⟨1,0,rfl⟩,Clock.outside r,rfl⟩

theorem overlap : Repeats (Clock.box Clock.G) ∧ Clock.Tagged (Clock.box Clock.G) :=
  ⟨⟨2,0,rfl⟩, Clock.into _⟩

end FrontierResearch.Ray
