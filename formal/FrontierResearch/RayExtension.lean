import FrontierResearch.RayAdvance

/-! A single extension preserves service and the positive certificates
for each key. A witnessed repetition only removes the meeting obligation. -/
namespace FrontierResearch.Ray
open Beta Strategy Cofinal Protect Tail

variable {x y z w u v : Tm} {p q : Table Tm} {c : Nat}

theorem keep (g : Good p) (l : Local G p q x)
    (m : Fixed q u v) (e : ¬ Same G x u) : Repeats u ∨ Demand q u := by
  have old : Fixed p u v := Classical.byContradiction fun n => e (l _ ⟨v,m,n⟩)
  apply (g (u,v) old).imp_right
  intro d t k
  obtain ⟨i,s⟩ := d t k
  exact ⟨i,outside l e s⟩

theorem resume (b : Base p q x y w c) (r : Exit x w c) (f : Fresh x)
    (e : Same G x z) : ∃ i, Route q w (stage z i) := by
  obtain ⟨j,t,m⟩ := r
  obtain ⟨n,k⟩ := late q f e
  obtain ⟨i,_,s⟩ := k (max n j) (Nat.le_max_left _ _)
  have h := b.2.2
  exact ⟨i,(permitted m (h j t)).trans ((beyond h t (Nat.le_max_right _ _)).trans s)⟩

theorem preserve (b : Base p q x y w c) (r : Exit x w c) (f : Fresh x) (g : Good p) :
    Good q := by
  rintro ⟨u,v⟩ k
  by_cases e : Same G x u
  · right
    intro z m
    obtain ⟨i,s⟩ := resume b r f (tr G e (down G (red G m)))
    exact ⟨i,((b.1.all _ _ k e).map b.1.valid).trans s⟩
  exact keep g b.1.near k e

theorem safe (s : G.Safe p) (g : Good q) (l : Local G p q x) (f : Fresh x) :
    G.Safe q := by
  intro u v k
  by_cases e : Same G x u
  · obtain ⟨i,h⟩ := jump g ((invariant e).mp f) (par_star (par_refl u))
    exact ⟨_,h,develops _ i⟩
  obtain ⟨z,a,d⟩ := G.reachDev s u
  exact ⟨_,outside l e a,d⟩

theorem assigned (m : Path (Fixed q) x w) (d : w ≠ x) : ∃ a, Fixed q x a := by
  cases m with
  | nil => exact (d rfl).elim
  | cons e _ => exact ⟨_,e⟩

theorem extend (v : G.Valid p) (s : G.Safe p) (g : Good p) (e : Same G x y) :
    ∃ q, (p ⊆ q ∧ G.Valid q ∧ G.Safe q ∧ G.Done q x) ∧ Good q ∧
      ((∃ z, Path (Fixed q) x z ∧ Path (Fixed q) y z) ∨ Repeats x) := by
  by_cases t : Repeats x
  · obtain ⟨q,b,l⟩ := localExtension G v s x
    refine ⟨q,b,?_,.inr t⟩
    rintro ⟨u,w⟩ m
    by_cases a : Same G x u
    · exact .inl (Classical.byContradiction fun n => (invariant a).mpr n t)
    exact keep g l m a
  obtain ⟨q,w,c,b,r,d⟩ := destination v g t e
  have h := preserve b r t g
  have a := b.1
  exact ⟨q,⟨a.sub,a.valid,safe s h a.near t,.inr (assigned a.first d),w,a.first,b.2.1⟩,
    h,.inl ⟨w,a.first,a.second⟩⟩

end FrontierResearch.Ray
