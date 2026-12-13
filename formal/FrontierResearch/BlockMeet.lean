import FrontierResearch.BlockRule

/-! A start either reaches a commitment to a periodic orbit or can
still reach some phase of every accessible orbit. -/
namespace FrontierResearch.Block
open Beta Strategy Cofinal Protect Tail DirectedReturn
open Ray (stage Repeats targets develops)
variable {p q : Table Tm} {x y u v w z t : Tm} {k : Nat}
variable {b : Warning}

def Marked (p : Table Tm) (x u : Tm) :=
  Route p x u ∧ (∃ v, Fixed p u v) ∧ ¬ Strong p u

theorem Marked.same (m : Marked p x u) : Same G x u :=
  down G (m.1.map fun _ _ e => e.1)

theorem casesFrom (p x) : ClearFrom p x ∨ ∃ u, Marked p x u := by
  by_cases h : ∃ u, Marked p x u
  · exact .inr h
  exact .inl fun u v r m => Classical.byContradiction fun n => h ⟨u,r,⟨_,m⟩,n⟩

theorem oneMarked (h : G.Valid p) (a : Sound b p) (r : ¬ Flag b x x)
    (e : Same G x y) (m : Marked p x u) (c : ClearFrom p y) :
    Share (G.Allows p) x y := by
  obtain ⟨j,l⟩ := m.2.1
  have f := ((a (u,j) l).1.resolve_left m.2.2).resolve_left
    fun z => r (z.move m.same m.same)
  obtain ⟨t,k,z,ut,d,uz,g⟩ := f.anchor h
  have yt := tr G (sym G e) (tr G m.same ut)
  obtain ⟨i,w⟩ := phase c (reaches G (recurrent d) yt)
  exact ⟨z,m.1.trans uz,w.trans (g i)⟩

theorem converge (h : G.Valid p) (a : Sound b p) (r : ¬ Flag b x x)
    (e : Same G x y) (f : Repeats x) : Share (G.Allows p) x y := by
  rcases casesFrom p x with c|⟨u,m⟩
  · rcases casesFrom p y with d|⟨v,n⟩
    · obtain ⟨t,xt,k,g⟩ := periods f
      have yt := reaches G (recurrent g) (tr G (sym G e) (down G xt))
      exact unmarked c d xt yt g
    have s : ¬ Flag b y y := fun l => r (l.move e e)
    obtain ⟨w,k,l⟩ := oneMarked h a s (sym G e) n c
    exact ⟨_,l,k⟩
  rcases casesFrom p y with d|⟨v,n⟩
  · exact oneMarked h a r e m d
  obtain ⟨i,k⟩ := m.2.1
  obtain ⟨j,l⟩ := n.2.1
  rcases (a (u,i) k).2 (v,j) l with t|t|t|⟨w,z,s⟩
  · exact (m.2.2 t).elim
  · exact (n.2.2 t).elim
  · exact (r (t.move m.same (tr G e n.same))).elim
  exact ⟨_,m.1.trans (z.map h),n.1.trans (s.map h)⟩

theorem many (h : G.Valid p) (a : Sound b p) (r : ¬ Flag b x x) (f : Repeats x)
    (l : List Tm) : ∃ w, G.Red (star x) w ∧ ∀ u ∈ l, Same G x u → Route p u w := by
  induction l with
  | nil => exact ⟨_,.nil _,by simp⟩
  | cons u l ih =>
    obtain ⟨w,s,k⟩ := ih
    by_cases e : Same G x u
    · have uw := tr G (sym G e) (down G ((G.develops x).trans s))
      have g : ¬ Flag b u u := fun t => r (t.move e e)
      obtain ⟨z,i,j⟩ := converge h a g uw (transfer e f)
      refine ⟨z,s.trans (j.map fun _ _ m => m.1),fun t m d => ?_⟩
      rcases List.mem_cons.mp m with rfl|w
      · exact i
      exact (k _ w d).trans j
    exact ⟨w,s,fun t m d => k _ ((List.mem_cons.mp m).resolve_left fun h => e (h ▸ d)) d⟩

end FrontierResearch.Block
