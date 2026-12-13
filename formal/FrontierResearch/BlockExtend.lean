import FrontierResearch.BlockKeep

/-! On detecting a cycle install fixed routes from all its phases.
The case distinction proves existence. It is not an input test. -/
namespace FrontierResearch.Block
open Beta Strategy Cofinal Protect Tail DirectedReturn
open Ray (stage Repeats targets develops)
variable {p q : Table Tm} {x y u v w z t : Tm} {k : Nat}
variable {b : Warning}

theorem collect (h : G.Valid p) (s : G.Safe p) (a : Sound b p)
    (r : ¬ Flag b x x) (f : Repeats x) (e : Same G x y) :
    ∃ q, (p ⊆ q ∧ G.Valid q ∧ G.Safe q ∧ G.Done q x) ∧
      Local G p q x ∧ LocalProof b q x ∧ Share (Fixed q) x y := by
  obtain ⟨t,xt,k,d⟩ := periods f
  let phases := (List.range (k+1)).map (stage t)
  let keys := p.map Prod.fst
  let l := x :: y :: (keys ++ phases)
  obtain ⟨w,dw,m⟩ := many h a r f l
  obtain ⟨q,_,v,g,_⟩ := attachList G (p := p) (q := p)
    ⟨List.Subset.refl _,h,fun _ ⟨_,i,n⟩ => (n i).elim⟩ (.nil w) l m
  have xw := g x List.mem_cons_self (refl G x)
  have visit (i) (j : i ∈ List.range (k+1)) : Path (Fixed q) (stage t i) w := by
    exact g _ (.tail _ (.tail _ (List.mem_append.mpr (.inr
      (List.mem_map.mpr ⟨i,j,rfl⟩))))) (down G (xt.trans (develops _ _)))
  have hub : Hub p q x y w := by
    refine ⟨v.sub,v.valid,?_,?_,xw,g y (.tail _ (.head _)) e⟩
    · intro u n
      exact ⟨w,(G.develops x).trans dw,(v.paths _ n).map fun _ _ i => (v.valid _ _ i).1⟩
    intro u j n xu
    by_cases old : Fixed p u j
    · exact g _ (.tail _ (.tail _ (List.mem_append.mpr (.inl
        (List.mem_map.mpr ⟨(u,j),old,rfl⟩))))) xu
    exact v.paths _ ⟨_,n,old⟩
  have tw : G.Red t w :=
    (visit 0 (List.mem_range.mpr (Nat.zero_lt_succ _))).map fun _ _ i => (v.valid _ _ i).1
  have rw := hereditary G (recurrent d) tw
  have near : Local G q q x := fun _ ⟨_,j,n⟩ => (n j).elim
  obtain ⟨o,⟨sub,triple⟩,left,all,mx,my⟩ :=
    finish G (List.Subset.refl _) v.valid (hub.safe s rw) near hub.all xw hub.second dw
  refine ⟨o,⟨v.sub.trans sub,triple⟩,?_,.inr (.inr ⟨w,all,?_⟩),w,mx,my⟩
  · rintro u ⟨j,i,n⟩
    by_cases z : Fixed q u j
    · exact hub.near _ ⟨j,z,n⟩
    exact left _ ⟨j,i,z⟩
  exact fun u j i xu => ⟨t,k,w,d,all _ _ i xu,fun n l => (visit n l).map fun _ _ z => sub z⟩

theorem extend (c : Covers b) (h : G.Valid p) (s : G.Safe p) (a : Sound b p)
    (e : Same G x y) :
    ∃ q, (p ⊆ q ∧ G.Valid q ∧ G.Safe q ∧ G.Done q x) ∧ Sound b q ∧
      (Share (Fixed q) x y ∨ Flag b x x) := by
  by_cases r : Flag b x x
  · obtain ⟨q,t,l⟩ := localExtension G h s x
    exact ⟨q,t,restore c a t.2.1 t.1 l (.inr (.inl r)),.inr r⟩
  by_cases f : Repeats x
  · obtain ⟨q,t,l,g,u⟩ := collect h s a r f e
    exact ⟨q,t,restore c a t.2.1 t.1 l g,.inl u⟩
  obtain ⟨q,w,k,m,j,d⟩ := Ray.destination h (a.good h) f e
  have o := m.1
  have g := restore c a o.valid o.sub o.near (fresh f m j)
  exact ⟨q,⟨o.sub,o.valid,Ray.safe s (g.good o.valid) o.near f,
    .inr (Ray.assigned o.first d),w,o.first,m.2.1⟩,g,.inl ⟨w,o.first,o.second⟩⟩

end FrontierResearch.Block
