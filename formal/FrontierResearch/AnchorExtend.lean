import FrontierResearch.AnchorInstall

/-! The finite avoidance argument needs readiness only inside the
class being extended. The case distinctions are existence proofs. -/
namespace FrontierResearch.Anchors
open Beta Strategy Cofinal Protect Tail Block DirectedReturn
open Ray (stage targets Repeats develops)

variable {p q : Table Tm} {x y z u v w t : Tm} {A : Tm → Prop}

theorem clear (h : G.Valid p) (a : Good A p) (b : ¬ Listed A x)
    (e : Same G x y) : Ends.Clear p y := by
  intro u v r m
  apply (a (u,v) m).resolve_right
  rintro ⟨t,d,g,s⟩
  exact b ⟨t,tr G e (tr G (down G (r.map fun _ _ i => i.1)) (related h s)),d,g⟩

theorem cofinite (h : G.Valid p) (a : Good A p) (b : ¬ Listed A x) :
    Ends.Most x (fun z => ∀ t, Same G x t → Route p t z) := by
  have c : Ends.Almost (fun z => ∀ e ∈ p, Same G x e.1 →
      ∃ n, Ends.Window p e.1 n (· ≠ z)) := by
    apply Ends.Almost.all (P := fun (e : Tm × Tm) z =>
      Same G x e.1 → ∃ n, Ends.Window p e.1 n (· ≠ z))
    rintro ⟨u,v⟩ m
    by_cases e : Same G x u
    · obtain ⟨n,g⟩ := (clear h a b e u v (.nil _) m).2
      exact (Ends.exceptions g).imp fun _ i _ => ⟨n,i⟩
    exact ⟨[],fun _ _ i => (e i).elim⟩
  apply c.imp
  intro z f i d t j
  have cover : Ends.CoversFrom p t (· ≠ z) :=
    fun u v r k => f (u,v) k (tr G j (down G (r.map fun _ _ l => l.1)))
  exact (Ends.access cover (tr G (sym G j) i) d).resolve_left fun g => g rfl

theorem finiteCase (c : Unique A) (h : G.Valid p) (s : G.Safe p) (a : Good A p)
    (e : Same G x y) (b : ¬ Listed A x) (d : Repeats x) (f : ¬ Ends.Infinite x) :
    Solved A p x y := by
  obtain ⟨w,i,r⟩ := many c h a x (x :: y :: p.map Prod.fst)
  obtain ⟨z,k,j⟩ := (clear h a b i).anchor (transfer i d)
  obtain ⟨q,g⟩ := gather h (fun u m e => (r u m e).trans j) e
  obtain ⟨o,v,l,all,u,t⟩ := finish G g.sub g.valid (g.safe s k.recurs) g.near
    g.all g.first g.second (g.dev k.recurs)
  have hub : Hub p o x y z := ⟨v.1,v.2.1,l,all,u,t⟩
  have m : Ends.Most x (Route o z) := by
    apply Classical.byContradiction
    intro no
    exact f fun list => Classical.byContradiction fun none =>
      no ⟨list,fun t j i f => (none ⟨t,i,f,j⟩).elim⟩
  exact ⟨o,v,restore a v.1 l (fun _ _ _ i =>
    .inl (Ends.collected hub k.recurs ⟨z,k,.nil _⟩ m i)),z,u,t⟩

theorem infiniteCase (h : G.Valid p) (s : G.Safe p) (a : Good A p) (e : Same G x y)
    (b : ¬ Listed A x) (d : Ends.Infinite x) (c : Ends.EscapeAt x) : Solved A p x y := by
  obtain ⟨z,_,r,k,j⟩ := Ends.choose c (p.map Prod.fst) (cofinite h a b)
  obtain ⟨q,g⟩ := gather h (fun t _ i => j t i) e
  obtain ⟨o,w,l,rw,ne,most⟩ := Ends.escape c g r k
  have visit : ∃ t, Periodic t ∧ Route o w t := by
    obtain ⟨list,f⟩ := most
    obtain ⟨t,i,d,n⟩ := d list
    exact ⟨t,d,f _ n i d⟩
  exact ⟨o,⟨l.sub,l.valid,l.safe s rw,.inr (Ray.assigned l.first ne),w,l.first,l.dev rw⟩,
    restore a l.sub l.near (fun _ _ _ i =>
      .inl (Ends.collected l rw visit most i)),w,l.first,l.second⟩

theorem extend (c : Unique A) (f : CoversFailures A) (h : G.Valid p) (s : G.Safe p)
    (a : Good A p) (e : Same G x y) : Solved A p x y := by
  by_cases b : Listed A x
  · exact install c h s a e b
  by_cases d : Repeats x
  · by_cases i : Ends.Infinite x
    · exact infiniteCase h s a e b i (Classical.byContradiction fun n => b (f x i n))
    exact finiteCase c h s a e b d i
  obtain ⟨q,w,k,m,j,ne⟩ := Ray.destination h (a.ray h) d e
  have g := Ray.preserve m j d (a.ray h)
  have l := m.1
  exact ⟨q,⟨l.sub,l.valid,Ray.safe s g l.near d,
    .inr (Ray.assigned l.first ne),w,l.first,m.2.1⟩,
    restore a l.sub l.near (fun _ _ r i =>
      .inl (Ends.fresh g r ((Ray.invariant i).mp d))),w,l.first,l.second⟩

end FrontierResearch.Anchors
