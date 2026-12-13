import FrontierResearch.EndRenew

/-! The three cases justify termination of the same positive search.
In particular the program never asks how many periodic terms exist. -/
namespace FrontierResearch.Ends
open Beta Strategy Cofinal Protect Tail Block
open Ray (stage targets Repeats develops)

variable {p q : Table Tm} {x y z u v w t : Tm} {n k : Nat}
open DirectedReturn

def Solved (p : Table Tm) (x y : Tm) :=
  ∃ q, (p ⊆ q ∧ G.Valid q ∧ G.Safe q ∧ G.Done q x) ∧ Ready q ∧ Share (Fixed q) x y

theorem many (a : Ready p) (x : Tm) (l : List Tm) :
    ∃ w, Same G x w ∧ ∀ u ∈ l, Same G x u → Route p u w := by
  induction l with
  | nil => exact ⟨x,refl G _,by simp⟩
  | cons u l ih =>
    obtain ⟨w,h,f⟩ := ih
    by_cases e : Same G x u
    · obtain ⟨z,r,s⟩ := meet a (tr G (sym G e) h)
      refine ⟨z,tr G e (down G (r.map fun _ _ k => k.1)),fun v m j => ?_⟩
      rcases List.mem_cons.mp m with rfl|i
      · exact r
      exact (f _ i j).trans s
    exact ⟨w,h,fun v m j => f _ ((List.mem_cons.mp m).resolve_left
      fun d => e (d ▸ j)) j⟩

theorem finiteCase (h : G.Valid p) (s : G.Safe p) (a : Ready p) (e : Same G x y)
    (d : Repeats x) (b : ¬ Infinite x) : Solved p x y := by
  obtain ⟨w,i,f⟩ := many a x (x :: y :: p.map Prod.fst)
  obtain ⟨z,r,j⟩ := anchor a (transfer i d)
  obtain ⟨q,g⟩ := gather h (fun u m k => (f u m k).trans j) e
  obtain ⟨k,v,l,o,u,t⟩ := finish G g.sub g.valid (g.safe s r.recurs) g.near
    g.all g.first g.second (g.dev r.recurs)
  have kHub : Hub p k x y z := ⟨v.1,v.2.1,l,o,u,t⟩
  have m : Most x (Route k z) := by
    apply Classical.byContradiction
    intro no
    exact b fun list => Classical.byContradiction fun none =>
      no ⟨list,fun t j i f => (none ⟨t,i,f,j⟩).elim⟩
  exact ⟨k,v,localize a l (fun _ _ _ => collected kHub r.recurs ⟨z,r,.nil _⟩ m),z,u,t⟩

theorem infiniteCase (c : EscapeAt x) (h : G.Valid p) (s : G.Safe p) (a : Ready p)
    (e : Same G x y) (b : Infinite x) : Solved p x y := by
  have m : Most x (fun z => ∀ t, Same G x t → Route p t z) :=
    (cofinite a).imp fun _ f i d t j => f t (tr G (sym G j) i) d
  obtain ⟨z,_,r,k,j⟩ := choose c (p.map Prod.fst) m
  obtain ⟨q,g⟩ := gather h (fun t _ i => j t i) e
  obtain ⟨o,w,l,rw,ne,most⟩ := escape c g r k
  have visit : ∃ t, Periodic t ∧ Route o w t := by
    obtain ⟨list,f⟩ := most
    obtain ⟨t,i,d,n⟩ := b list
    exact ⟨t,d,f _ n i d⟩
  exact ⟨o,⟨l.sub,l.valid,l.safe s rw,.inr (Ray.assigned l.first ne),w,l.first,l.dev rw⟩,
    localize a l.near (fun _ _ _ => collected l rw visit most),w,l.first,l.second⟩

theorem extend (c : EscapeCondition) (h : G.Valid p) (s : G.Safe p) (a : Ready p)
    (e : Same G x y) : Solved p x y := by
  by_cases d : Repeats x
  · by_cases b : Infinite x
    · exact infiniteCase (c _ b) h s a e b
    exact finiteCase h s a e d b
  obtain ⟨q,w,k,m,j,ne⟩ := Ray.destination h a.good d e
  have g := Ray.preserve m j d a.good
  have l := m.1
  exact ⟨q,⟨l.sub,l.valid,Ray.safe s g l.near d,
    .inr (Ray.assigned l.first ne),w,l.first,m.2.1⟩,
    localize a l.near (fun _ _ r i => fresh g r ((Ray.invariant i).mp d)),w,l.first,l.second⟩

end FrontierResearch.Ends
