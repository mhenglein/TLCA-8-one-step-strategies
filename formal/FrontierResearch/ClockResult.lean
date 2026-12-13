import FrontierResearch.ClockRange

/-! Keep every previous guarantee and add full coverage of all tagged
classes. No total recursive radius covers these added classes, and
the same obstruction survives outside the tagged classes as well. -/
namespace FrontierResearch.Clock
open Beta Strategy Enumeration Strict Eff Protect DirectedBeta

theorem retain {f g : Tm → Tm} {x y}
    (eq : ∀ t, ¬ Tagged t → ∀ i, Cofinal.System.iterate g t i = Cofinal.System.iterate f t i)
    (c : Converts x y) (n : ¬ Tagged x) (h : Intersect f x y) : Intersect g x y := by
  have u : ¬ Tagged y := fun ⟨t,e⟩ => n ⟨t,c.trans e⟩
  obtain ⟨i,j,d⟩ := h
  exact ⟨i,j,(eq x n i).trans (d.trans (eq y u j).symm)⟩

def radius (b : Nat → Nat → Nat) (u v : Tm) :=
  b (TreeCode.encode u) (TreeCode.encode v)

theorem stronger (b : Nat → Nat → Nat) (hb : Recursive.Binary b) :
    ∃ f, EffectiveStrategy f ∧ Legal f ∧ (∀ t, Proper.Acts f t) ∧ Catches f ∧
    ∀ x y, Converts x y → Intersect f x y ∨ (Proper.Hard (radius b) x ∧ ¬ Tagged x) := by
  obtain ⟨g,a,l,_,c,m⟩ := Proper.numerical b hb
  obtain ⟨k,e,u,d,w,v⟩ := improve g a l c
  refine ⟨Proper.repair k,Proper.effective e,fun x => Proper.legalAt (Proper.moves u x),
    Proper.moves u,?_,?_⟩
  · intro x y h
    obtain ⟨i,p⟩ := d x y h
    obtain ⟨j,r⟩ := Proper.kept k x i
    exact ⟨j,by rw [r]; exact p⟩
  intro x y xy
  by_cases n : Tagged x
  · exact .inl (Proper.meetings (w _ _ n xy))
  exact (m _ _ xy).imp (fun r => Proper.meetings (retain v xy n r)) fun h => ⟨h,n⟩

/-- A comparison on codes is included in the family formulation. -/
theorem boolean (b : Nat → Nat → Nat) (hb : Recursive.Binary b) :
    Switch.Decider (fun x y => decide (radius b x y = 1)) :=
  fun hx hy => (hx.num.binary hy.num hb).eq (C.const _ 1)

def Far (b : Nat → Nat → Nat) (x y : Tm) :=
  Proper.Pair x y ∧ Converts x y ∧ ∀ z,
    z ∈ ball betaSystem x (radius b x y) → z ∉ ball betaSystem y (radius b x y)

theorem hard {b x y} (m : Far b x y) : Proper.Hard (radius b) x := by
  obtain ⟨⟨_,_,r,s,a,d,n⟩,c,k⟩ := m
  exact ⟨x,y,.refl _,Proper.reaches s c,r,s,a,d,n,k⟩

theorem far (b : Nat → Nat → Nat) (hb : Recursive.Binary b) :
    (∃ x y, Far b (box x) (box y)) ∧ (∃ x y, Far b x y ∧ ¬ Tagged x ∧ ¬ Tagged y) := by
  let t := near betaSystem (radius b)
  have d : Switch.Decider t.close :=
    effectiveNear _ Tail.dev (limit := radius b) fun a c => a.num.binary c.num hb
  have extract {x y} (p : Proper.Pair x y) (e : Converts x y ↔ t.close x y = false) :
      Far b x y := by
    have no : t.close x y = false := by
      cases r : t.close x y with
      | false => rfl
      | true =>
        obtain ⟨z,a,c⟩ := t.sound x y r
        exact r.symm.trans (e.mp ((converted (ofPath a)).trans
          (graph.reverse (converted (ofPath c)))))
    refine ⟨p,e.mpr no,fun z a c => ?_⟩
    have k : t.close x y = true := List.any_eq_true.mpr ⟨z,a,decide_eq_true c⟩
    simp [k] at no
  obtain ⟨x,y,p,e⟩ := against d
  obtain ⟨u,v,q,j,k,w⟩ := alsoOutside d
  exact ⟨⟨x,y,extract p e⟩,⟨u,v,extract q w,j,k⟩⟩

/-- One fixed strategy beats every proposed total radius on some
distinct closed recurrent proper forks in its guaranteed region. -/
theorem unbounded :
    ∃ f, EffectiveStrategy f ∧ Legal f ∧ Catches f ∧
      (∀ x y, Tagged x → Converts x y → Intersect f x y) ∧
      ∀ b, Recursive.Binary b → ∃ x y, Tagged x ∧ Far b x y ∧ Intersect f x y := by
  obtain ⟨g,e,l,c,m,_⟩ := improve A effectiveStrategies.1 oneStep (fun _ _ => cofinal)
  refine ⟨g,e,l,c,m,fun b hb => ?_⟩
  obtain ⟨x,y,h⟩ := (far b hb).1
  exact ⟨_,_,into x,h,m _ _ (into x) h.2.1⟩

end FrontierResearch.Clock
