import FrontierResearch.RayControls

/-! One strategy simultaneously covers the nonrepeating and the
counter classes. Removing avoidable self-loops retains this guarantee. -/
namespace FrontierResearch.Ray
open Beta Tm Strategy Cofinal Strict DirectedBeta Enumeration Diagonal Eff Tail

theorem uniform :
    ∃ f, EffectiveStrategy f ∧ Legal f ∧ (∀ t, Proper.Acts f t) ∧ Catches f ∧
      ∀ x y, Converts x y → Intersect f x y ∨ (Repeats x ∧ ¬ Clock.Tagged x) := by
  obtain ⟨g,a,l,c,m⟩ := program
  obtain ⟨k,e,u,d,w,v⟩ := Clock.improve g a l c
  refine ⟨Proper.repair k,Proper.effective e,fun x => Proper.legalAt (Proper.moves u x),
    Proper.moves u,?_,?_⟩
  · intro x y h
    obtain ⟨i,p⟩ := d x y h
    obtain ⟨j,r⟩ := Proper.kept k x i
    exact ⟨j,by rw [r]; exact p⟩
  intro x y xy
  by_cases n : Clock.Tagged x
  · exact .inl (Proper.meetings (w _ _ n xy))
  exact (m _ _ xy).imp (fun r => Proper.meetings (Clock.retain v xy n r)) fun h => ⟨h,n⟩

theorem periodicCore {x} (a : Repeats x) :
    ∃ u, Multi x u ∧ RecurrentTerm u ∧ ∃ j, stage u (j+1) = u := by
  obtain ⟨i,j,h⟩ := a
  rw [add] at h
  refine ⟨_,ofPath (develops x i),?_,j,h⟩
  rw [Nat.add_comm,add] at h
  apply (certificate _).mpr
  have r := ofPath (develops (stage (stage x i) 1) j)
  rw [h] at r
  exact r

theorem contrast :
    ∃ f, EffectiveStrategy f ∧ Legal f ∧ Catches f ∧
       (∀ x y, Converts start x → Converts x y → Intersect f x y) ∧
       (∀ a x y, Converts (Clock.box a) x → Converts x y → Intersect f x y) := by
  obtain ⟨f,a,b,_,c,m⟩ := uniform
  refine ⟨f,a,b,c,?_,?_⟩
  · intro x y e h
    obtain ⟨_,p,q⟩ := joined e
    exact (m x y h).resolve_right fun r =>
      (invariant ⟨_,toPath p,toPath q⟩).mp growing r.1
  intro t x y e h
  exact (m x y h).resolve_right fun r => r.2 ⟨t,graph.reverse e⟩

end FrontierResearch.Ray
