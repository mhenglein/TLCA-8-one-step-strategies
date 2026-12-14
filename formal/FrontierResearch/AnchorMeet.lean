import FrontierResearch.EndProgram
import FrontierResearch.BlockProgram

/-! A partial transversal is allowed to omit entire classes. Its sole
role is to identify a common starting term for fixed paths. -/
namespace FrontierResearch.Anchors
open Beta Strategy Cofinal Protect Tail Block DirectedReturn
open Ray (stage targets Repeats develops)

variable {p q : Table Tm} {x y z u v w t : Tm} {A : Tm → Prop}

def Unique (A : Tm → Prop) :=
  ∀ u v, Periodic u → Periodic v → A u → A v → Same G u v → u = v

def Listed (A : Tm → Prop) (x : Tm) := ∃ t, Same G x t ∧ Periodic t ∧ A t

def CoversFailures (A : Tm → Prop) :=
  ∀ x, Ends.Infinite x → ¬ Ends.EscapeAt x → Listed A x

def Entry (A : Tm → Prop) (p : Table Tm) (u : Tm) :=
  Ends.Key p u ∨ ∃ t, Periodic t ∧ A t ∧ Share (Fixed p) u t

def Good (A : Tm → Prop) (p : Table Tm) := ∀ e ∈ p, Entry A p e.1

theorem related (h : G.Valid p) (r : Share (Fixed p) x y) : Same G x y :=
  let ⟨z,i,j⟩ := r
  ⟨z,i.map fun _ _ e => (h _ _ e).1,j.map fun _ _ e => (h _ _ e).1⟩

theorem Good.ray (a : Good A p) (h : G.Valid p) : Ray.Good p := by
  rintro ⟨u,v⟩ m
  rcases a (u,v) m with ⟨b,_⟩|⟨t,d,_,s⟩
  · rcases b with f|⟨t,d,r⟩
    · exact .inr f
    exact .inl (transfer (sym G (down G (r.map fun _ _ k => k.1))) d.repeats)
  exact .inl (transfer (sym G (related h s)) d.repeats)

/-- An allowed path agrees with a fixed one until either path ends. -/
theorem fork (h : G.Valid p) (a : Path (Fixed p) t u) (b : Route p t v) :
    Share (G.Allows p) u v := by
  induction a with
  | nil => exact ⟨_,b,.nil _⟩
  | cons e r ih =>
    cases b with
    | nil => exact ⟨_,.nil _,(Path.cons e r).map h⟩
    | cons k s => exact ih ((k.2 _ e).symm ▸ s)

def Bound (A : Tm → Prop) (p : Table Tm) (x t : Tm) :=
  Periodic t ∧ A t ∧ ∃ z, Route p x z ∧ Path (Fixed p) t z

theorem split (h : G.Valid p) (a : Good A p) (x : Tm) :
    Ends.Clear p x ∨ ∃ t, Same G x t ∧ Bound A p x t := by
  apply Classical.or_iff_not_imp_right.mpr
  intro no u v r m
  apply (a (u,v) m).resolve_right
  rintro ⟨t,d,b,s⟩
  have e := tr G (down G (r.map fun _ _ k => k.1)) (related h s)
  obtain ⟨z,i,j⟩ := s
  exact no ⟨t,e,d,b,z,r.trans (i.map h),j⟩

theorem against (h : G.Valid p) (a : Bound A p x t) (b : Share (G.Allows p) y t) :
    Share (G.Allows p) x y := by
  obtain ⟨u,r,s⟩ := a.2.2
  obtain ⟨v,i,j⟩ := b
  obtain ⟨w,k,l⟩ := fork h s j
  exact ⟨w,r.trans k,i.trans l⟩

theorem meet (c : Unique A) (h : G.Valid p) (a : Good A p) (e : Same G x y) :
    Share (G.Allows p) x y := by
  by_cases d : Repeats x
  · rcases split h a x with i|⟨t,xt,f⟩
    · rcases split h a y with j|⟨t,yt,g⟩
      · obtain ⟨t,b,r⟩ := i.anchor d
        obtain ⟨z,s,k⟩ := j.sharing (tr G (sym G e) (down G (r.map fun _ _ l => l.1))) b
        exact ⟨z,r.trans k,s⟩
      obtain ⟨z,r,s⟩ := against h g (i.sharing (tr G e yt) g.1)
      exact ⟨z,s,r⟩
    apply against h f
    rcases split h a y with j|⟨v,yv,g⟩
    · exact j.sharing (tr G (sym G e) xt) f.1
    have eq := c t v f.1 g.1 f.2.1 g.2.1 (tr G (sym G xt) (tr G e yv))
    subst v
    obtain ⟨z,r,s⟩ := g.2.2
    exact ⟨z,r,s.map h⟩
  obtain ⟨i,f⟩ := Ray.allLate (a.ray h) d e
  obtain ⟨j,g⟩ := Ray.allLate (a.ray h) ((Ray.invariant e).mp d) (refl G _)
  exact ⟨_,f (i+j) (by omega),g _ (by omega)⟩

end FrontierResearch.Anchors
