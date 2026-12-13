import FrontierResearch.BlockMeet

/-! Extend in one class. Other classes retain their fixed paths and
all their earlier certificates, including paths with unfixed choices. -/
namespace FrontierResearch.Block
open Beta Strategy Cofinal Protect Tail DirectedReturn
open Ray (stage Repeats targets develops)
variable {p q : Table Tm} {x y u v w z t : Tm} {k : Nat}
variable {b : Warning}

def LocalProof (b : Warning) (q : Table Tm) (x : Tm) :=
  (∀ u v, Fixed q u v → Same G x u → Strong q u) ∨
  Flag b x x ∨ (∃ z, Collected G q x z ∧ ∀ u v, Fixed q u v → Same G x u → Camp q u)

theorem oldKey (l : Local G p q x) (d : ¬ Same G x u) (m : Fixed q u v) : Fixed p u v :=
  Classical.byContradiction fun n => d (l _ ⟨_,m,n⟩)

theorem Strong.keep (a : Strong p u) (l : Local G p q x) (d : ¬ Same G x u) : Strong q u := by
  intro t m
  obtain ⟨n,h⟩ := a _ m
  exact ⟨n,fun i k => outside l d (h i k)⟩

theorem Camp.keep (a : Camp p u) (l : p ⊆ q) : Camp q u := by
  obtain ⟨t,k,z,r,m,f⟩ := a
  exact ⟨t,k,z,r,m.map fun _ _ e => l e,fun i h => (f i h).map fun _ _ e => l e⟩

theorem restore (c : Covers b) (a : Sound b p) (h : G.Valid q)
    (s : p ⊆ q) (l : Local G p q x) (g : LocalProof b q x) : Sound b q := by
  have ready {u v} (m : Fixed q u v) : ReadyAt b q u := by
    by_cases d : Same G x u
    · rcases g with t|t|⟨_,_,t⟩
      · exact .inl (t _ _ m d)
      · exact .inr (.inl (t.move (sym G d) (sym G d)))
      exact .inr (.inr (t _ _ m d))
    rcases (a (u,v) (oldKey l d m)).1 with t|t|t
    · exact .inl (Strong.keep t l d)
    · exact .inr (.inl t)
    exact .inr (.inr (t.keep s))
  rintro ⟨u,v⟩ m
  refine ⟨ready m,?_⟩
  rintro ⟨w,z⟩ n
  by_cases same : Same G u w
  · by_cases d : Same G x u
    · have e := tr G d same
      rcases g with t|t|⟨k,r,_⟩
      · exact .inl (t _ _ m d)
      · exact .inr (.inr (.inl (t.move (sym G d) (sym G e))))
      exact .inr (.inr (.inr ⟨k,r _ _ m d,r _ _ n e⟩))
    have e : ¬ Same G x w := fun i => d (tr G i (sym G same))
    rcases (a (u,v) (oldKey l d m)).2 (w,z) (oldKey l e n) with t|t|t|⟨k,r,f⟩
    · exact .inl (Strong.keep t l d)
    · exact .inr (.inl (Strong.keep t l e))
    · exact .inr (.inr (.inl t))
    exact .inr (.inr (.inr ⟨k,r.map fun _ _ j => s j,f.map fun _ _ j => s j⟩))
  rcases (ready m).split h with r|r
  · rcases (ready n).split h with t|t
    · exact .inr (.inr (.inl (separate c r t same)))
    exact .inr (.inl t)
  exact .inl r

theorem fresh (f : Ray.Fresh x) (m : Ray.Base p q x y w k) (r : Ray.Exit x w k) :
    LocalProof b q x := by
  left
  intro u v h e z i
  have r0 := tr G e (down G (red G i))
  obtain ⟨j,d,a⟩ := r
  obtain ⟨b1,c⟩ := Ray.late q f r0
  obtain ⟨b2,g⟩ := Ray.clear q ((Ray.invariant r0).mp f)
  obtain ⟨n,nn,s⟩ := c (j+b1+b2) (by omega)
  have t := m.2.2
  have wj := Ray.permitted a (t j d)
  have wn := wj.trans ((Ray.beyond t d (show j ≤ j+b1+b2 by omega)).trans s)
  refine ⟨n,fun l _ => ((m.1.all _ _ h e).map m.1.valid).trans (wn.trans ?_)⟩
  exact Ray.beyond g (by omega) (by omega)

end FrontierResearch.Block
