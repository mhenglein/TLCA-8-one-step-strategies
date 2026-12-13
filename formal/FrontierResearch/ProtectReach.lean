import FrontierResearch.DirectedReturn

/-! Given any valid safe table, a missed directed join requires two
distinct recurrent branching keys with no fixed meeting. -/
namespace FrontierResearch.Protect
open Cofinal Escape DirectedReturn
variable {α : Type} (g : System α) {x y z t : α} {p q : Table α}

abbrev Same (x y : α) := g.Meets g.Edge x y
theorem refl (x) : Same g x x := ⟨x,.nil _,.nil _⟩
theorem sym (h : Same g x y) : Same g y x := by
  obtain ⟨z,u,v⟩ := h
  exact ⟨z,v,u⟩
theorem tr (h : Same g x y) (k : Same g y z) : Same g x z := by
  obtain ⟨a,u,v⟩ := h
  obtain ⟨b,w,r⟩ := k
  obtain ⟨c,h,j⟩ := g.join v w
  exact ⟨c,u.trans h,r.trans j⟩
theorem down (h : g.Red x y) : Same g x y := ⟨y,h,.nil _⟩
theorem reaches (r : Recurrent g t) (h : Same g x t) : g.Red x t := by
  obtain ⟨w,xw,tw⟩ := h
  exact xw.trans (r w tw)

def Fork (u : α) := ∃ v w, g.Edge u v ∧ g.Edge u w ∧ v ≠ w
def Key (p : Table α) (u : α) := Recurrent g u ∧ Fork g u ∧ ∃ v, Fixed p u v
def Share (r : α → α → Prop) (u v : α) := ∃ w, Path r u w ∧ Path r v w

theorem blocked (hp : g.Valid p) (r : Recurrent g x) (h : g.Red x y) :
    Path (g.Allows p) x y ∨ ∃ v, Path (g.Allows p) x v ∧ Key g p v := by
  induction h with
  | nil => exact .inl (.nil _)
  | @cons a b c e _ ih =>
    by_cases he : g.Allows p a b
    · rcases ih (hereditary g r (.one e)) with h|⟨v,m,k⟩
      · exact .inl (.cons he h)
      exact .inr ⟨v,.cons he m,k⟩
    right
    have f : ∃ v, Fixed p a v ∧ v ≠ b := by
      apply Classical.byContradiction
      intro no
      exact he ⟨e,fun v h => Classical.byContradiction fun ne => no ⟨_,h,ne⟩⟩
    obtain ⟨v,h,ne⟩ := f
    exact ⟨a,.nil _,r,⟨v,b,(hp _ _ h).1,e,ne⟩,v,h⟩

theorem approach (hp : g.Valid p) (hs : g.Safe p) (r : Recurrent g t) (h : Same g x t) :
    Path (g.Allows p) x t ∨ ∃ v, Path (g.Allows p) x v ∧ Key g p v := by
  obtain ⟨w,xw,tw⟩ := g.relative (g.reachDev hs) (reaches g r h)
  rcases blocked g hp (hereditary g r tw) (r w tw) with a|⟨v,m,k⟩
  · exact .inl (xw.trans a)
  exact .inr ⟨v,xw.trans m,k⟩

def Ready (p : Table α) (x : α) :=
  ∀ u v, Same g x u → Same g x v → Key g p u → Key g p v →
    Share (Fixed p) u v

/-- In a terminal component, any two allowed orbits can still be
steered to a common point if the branching keys already agree. -/
theorem converge (hp : g.Valid p) (hs : g.Safe p) (ok : Ready g p x)
    {u v} (a : Same g x u) (b : Same g x v) :
    Share (g.Allows p) u v := by
  have uv := tr g (sym g a) b
  by_cases esc : Escapes g u
  · exact common g hs esc uv
  have term : ∃ t, g.Red u t ∧ Recurrent g t := by
    apply Classical.byContradiction
    intro no
    apply esc
    intro t h
    apply Classical.byContradiction
    intro k
    exact no ⟨t,h,fun z r => Classical.byContradiction fun nr => k ⟨z,r,nr⟩⟩
  obtain ⟨t,ut,r⟩ := term
  have hit {i j} (ij : Same g i j) (key : Key g p j) :
      ∃ w, Path (g.Allows p) i w ∧ Key g p w := by
    rcases approach g hp hs key.1 ij with w|w
    · exact ⟨_,w,key⟩
    exact w
  by_cases k : ∃ j, Same g x j ∧ Key g p j
  · obtain ⟨j,xj,key⟩ := k
    obtain ⟨s,us,ks⟩ := hit (tr g (sym g a) xj) key
    obtain ⟨l,vl,kl⟩ := hit (tr g (sym g b) xj) key
    obtain ⟨z,sz,lz⟩ := ok s l (tr g a (down g (us.map fun _ _ e => e.1)))
      (tr g b (down g (vl.map fun _ _ e => e.1))) ks kl
    exact ⟨z,us.trans (sz.map hp),vl.trans (lz.map hp)⟩
  have clear {i} (xi : Same g x i) : Path (g.Allows p) i t := by
    rcases approach g hp hs r (tr g (sym g xi) (tr g a (down g ut))) with h|⟨w,m,d⟩
    · exact h
    exact (k ⟨w,tr g xi (down g (m.map fun _ _ e => e.1)),d⟩).elim
  exact ⟨t,clear a,clear b⟩

/-- Finitely many related starts can be steered together. The endpoint
is below the requested development, so the ordinary cofinality demand holds. -/
theorem many (hp : g.Valid p) (hs : g.Safe p) (ok : Ready g p x) (l : List α) :
    ∃ w, g.Red (g.dev x) w ∧ ∀ u ∈ l, Same g x u → Path (g.Allows p) u w := by
  induction l with
  | nil => exact ⟨_,.nil _,by simp⟩
  | cons u l ih =>
    obtain ⟨w,dw,paths⟩ := ih
    by_cases a : Same g x u
    · obtain ⟨z,uz,wz⟩ := converge g hp hs ok a (down g ((g.develops x).trans dw))
      refine ⟨z,dw.trans (wz.map fun _ _ e => e.1),?_⟩
      intro i m h
      rcases List.mem_cons.mp m with rfl|e
      · exact uz
      exact (paths i e h).trans wz
    exact ⟨_,dw,fun i m h => paths i ((List.mem_cons.mp m).resolve_left
      fun e => a (e ▸ h)) h⟩

end FrontierResearch.Protect
