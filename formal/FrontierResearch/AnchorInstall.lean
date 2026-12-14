import FrontierResearch.AnchorMeet

/-! Lock a finite family to a common endpoint. An extension in
another class preserves both kinds of evidence. -/
namespace FrontierResearch.Anchors
open Beta Strategy Cofinal Protect Tail Block DirectedReturn
open Ray (stage targets Repeats develops)

variable {p q : Table Tm} {x y z u v w t : Tm} {A : Tm → Prop}

def Solved (A : Tm → Prop) (p : Table Tm) (x y : Tm) :=
  ∃ q, (p ⊆ q ∧ G.Valid q ∧ G.Safe q ∧ G.Done q x) ∧ Good A q ∧ Share (Fixed q) x y

theorem restore (a : Good A p) (sub : p ⊆ q) (l : Local G p q x)
    (g : ∀ u v, Fixed q u v → Same G x u → Entry A q u) : Good A q := by
  rintro ⟨u,v⟩ m
  by_cases e : Same G x u
  · exact g _ _ m e
  rcases a (u,v) (oldKey l e m) with k|⟨t,d,b,z,r,s⟩
  · exact .inl (Ends.keep k l e)
  exact .inr ⟨t,d,b,z,r.map fun _ _ i => sub i,s.map fun _ _ i => sub i⟩

theorem many (c : Unique A) (h : G.Valid p) (a : Good A p) (x : Tm) (l : List Tm) :
    ∃ w, Same G x w ∧ ∀ u ∈ l, Same G x u → Route p u w := by
  induction l with
  | nil => exact ⟨x,refl G _,by simp⟩
  | cons u l ih =>
    obtain ⟨w,i,f⟩ := ih
    by_cases e : Same G x u
    · obtain ⟨z,r,s⟩ := meet c h a (tr G (sym G e) i)
      refine ⟨z,tr G e (down G (r.map fun _ _ k => k.1)),fun v m j => ?_⟩
      rcases List.mem_cons.mp m with rfl|k
      · exact r
      exact (f _ k j).trans s
    exact ⟨w,i,fun v m j => f _ ((List.mem_cons.mp m).resolve_left
      fun d => e (d ▸ j)) j⟩

theorem install (c : Unique A) (h : G.Valid p) (s : G.Safe p) (a : Good A p)
    (e : Same G x y) (b : Listed A x) : Solved A p x y := by
  obtain ⟨t,xt,d,mark⟩ := b
  let l := t :: x :: y :: p.map Prod.fst
  obtain ⟨w,_,m⟩ := many c h a x l
  obtain ⟨q,_,v,g,_⟩ := attachList G (p := p) (q := p)
    ⟨List.Subset.refl _,h,fun _ ⟨_,i,n⟩ => (n i).elim⟩ (.nil w) l m
  have tw := g t (.head _) xt
  have xw := g x (.tail _ (.head _)) (refl G x)
  have hub : Hub p q x y w := by
    refine ⟨v.sub,v.valid,?_,?_,xw,g y (.tail _ (.tail _ (.head _))) e⟩
    · intro u n
      exact related v.valid ⟨w,xw,v.paths _ n⟩
    intro u j n xu
    by_cases old : Fixed p u j
    · exact g _ (.tail _ (.tail _ (.tail _ (List.mem_map.mpr ⟨(u,j),old,rfl⟩)))) xu
    exact v.paths _ ⟨_,n,old⟩
  have rw := hereditary G d.recurs (tw.map fun _ _ i => (v.valid _ _ i).1)
  obtain ⟨o,k,near,all,mx,my⟩ := finish G (List.Subset.refl q) v.valid (hub.safe s rw)
    (fun _ ⟨_,j,n⟩ => (n j).elim) hub.all xw hub.second (hub.dev rw)
  have sub := v.sub.trans k.1
  have loc : Local G p o x := by
    rintro u ⟨j,i,n⟩
    by_cases z : Fixed q u j
    · exact hub.near _ ⟨j,z,n⟩
    exact near _ ⟨j,i,z⟩
  exact ⟨o,⟨sub,k.2⟩,restore a sub loc fun u j i xu =>
    .inr ⟨t,d,mark,w,all u j i xu,tw.map fun _ _ r => k.1 r⟩,w,mx,my⟩

end FrontierResearch.Anchors
