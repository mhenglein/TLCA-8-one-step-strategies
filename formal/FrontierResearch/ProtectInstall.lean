import FrontierResearch.ProtectReach

/-! Commit an entire finite family to the same destination. -/
namespace FrontierResearch.Protect
open Cofinal Escape DirectedReturn
variable {α : Type} (g : System α) {x y z t w : α} {p q : Table α}

structure Bundle (p q : Table α) (z : α) : Prop where
  sub : p ⊆ q
  valid : g.Valid q
  paths : ∀ u, System.Fresh p q u → Path (Fixed q) u z

theorem attach (h : Bundle g p q z) (r : Path (g.Allows p) x w)
    (wz : Path (Fixed q) w z) :
    ∃ l, q ⊆ l ∧ Bundle g p l z ∧ Path (Fixed l) x z ∧
      ∀ u, System.Fresh q l u → g.Red u w := by
  induction r with
  | nil => exact ⟨q,List.Subset.refl _,h,wz,fun _ ⟨_,e,k⟩ => (k e).elim⟩
  | @cons a b _ e m ih =>
    obtain ⟨l,ql,d,bz,new⟩ := ih wz
    by_cases put : ∃ v, Fixed l a v
    · obtain ⟨v,av⟩ := put
      refine ⟨l,ql,d,?_,new⟩
      by_cases old : Fixed p a v
      · exact .cons (e.2 _ old ▸ av) bz
      exact d.paths a ⟨_,av,old⟩
    have sub : l ⊆ (a,b) :: l := fun _ e => List.mem_cons_of_mem _ e
    have az : Path (Fixed ((a,b) :: l)) a z :=
      .cons List.mem_cons_self (bz.map fun _ _ f => sub f)
    refine ⟨_,ql.trans sub,⟨d.sub.trans sub,g.add d.valid
      (fun _ k => put ⟨_,k⟩) e.1,?_⟩,az,?_⟩
    · rintro u ⟨v,pair,notp⟩
      rcases List.mem_cons.mp pair with eq|j
      · cases Prod.mk.inj eq
        subst_vars
        exact az
      exact (d.paths u ⟨v,j,notp⟩).map fun _ _ f => sub f
    · rintro u ⟨v,pair,notq⟩
      rcases List.mem_cons.mp pair with eq|j
      · cases Prod.mk.inj eq
        subst_vars
        exact .cons e.1 (m.map fun _ _ f => f.1)
      exact new u ⟨v,j,notq⟩

theorem attachList (h : Bundle g p q z) (wz : Path (Fixed q) w z)
    (l : List α) (all : ∀ u ∈ l, Same g x u → Path (g.Allows p) u w) :
    ∃ k, q ⊆ k ∧ Bundle g p k z ∧
      (∀ u ∈ l, Same g x u → Path (Fixed k) u z) ∧
      ∀ u, System.Fresh q k u → g.Red u w := by
  induction l with
  | nil => exact ⟨q,List.Subset.refl _,h,by simp,fun _ ⟨_,e,n⟩ => (n e).elim⟩
  | cons v l ih =>
    obtain ⟨k,sub,d,paths,into⟩ := ih fun u m => all u (List.mem_cons_of_mem _ m)
    by_cases a : Same g x v
    · obtain ⟨r,kr,b,pv,n⟩ := attach g d (all v List.mem_cons_self a)
        (wz.map fun _ _ f => sub f)
      refine ⟨r,sub.trans kr,b,?_,?_⟩
      · intro u m s
        rcases List.mem_cons.mp m with rfl|e
        · exact pv
        exact (paths u e s).map fun _ _ f => kr f
      · rintro u ⟨j,m,o⟩
        by_cases t : Fixed k u j
        · exact into u ⟨_,t,o⟩
        exact n u ⟨_,m,t⟩
    refine ⟨k,sub,d,?_,into⟩
    intro u m s
    exact paths u ((List.mem_cons.mp m).resolve_left fun e => a (e ▸ s)) s

theorem installList (hp : g.Valid p) (hs : g.Safe p)
    (l : List α) (all : ∀ u ∈ l, Same g x u → Path (g.Allows p) u w) :
    ∃ k z, Bundle g p k z ∧ g.Safe k ∧ g.Red w z ∧
      ∀ u ∈ l, Same g x u → Path (Fixed k) u z := by
  by_cases r : Recurrent g w
  · obtain ⟨k,_,d,paths,_⟩ := attachList g (p := p) (q := p)
      ⟨List.Subset.refl _,hp,fun _ ⟨_,e,n⟩ => (n e).elim⟩ (.nil w) l all
    refine ⟨k,w,d,?_,.nil _,paths⟩
    intro u _ _
    obtain ⟨z,pz,dz⟩ := g.reachDev hs u
    suffices ∀ v, Path (g.Allows p) v z → g.Red u v →
        g.Meets (g.Allows k) v (g.dev u) from this u pz (.nil _)
    clear pz
    intro v route
    induction route with
    | nil => exact fun _ => ⟨_,.nil _,dz⟩
    | @cons a b _ e _ ih =>
      intro ua
      by_cases new : System.Fresh p k a
      · have path := (d.paths a new).map d.valid
        have uw := ua.trans (path.map fun _ _ f => f.1)
        exact ⟨w,path,reaches g r (g.join (g.develops u) uw)⟩
      obtain ⟨j,bj,tj⟩ := ih dz (ua.trans (.one e.1))
      exact ⟨j,.cons ⟨e.1,fun v m => e.2 v
        (Classical.byContradiction fun a => new ⟨v,m,a⟩)⟩ bj,tj⟩
  have out := mt (recurrent_iff g).mpr r
  obtain ⟨v,wv,dv⟩ := g.reachDev hs w
  obtain ⟨q,z,dz,h,wz⟩ := enter g hp wv dv
  have b : Bundle g p q z := ⟨h.sub,h.valid,fun u m => (h.paths u m).2⟩
  obtain ⟨k,_,d,paths,n⟩ := attachList g b wz l all
  refine ⟨k,z,d,g.preserve (t := g.dev w) hs d.valid ?_,(g.develops w).trans dz,paths⟩
  intro u m
  refine ⟨?_,z,d.paths u m,dz⟩
  obtain ⟨j,e,o⟩ := m
  by_cases s : Fixed q u j
  · exact (h.paths u ⟨j,s,o⟩).1
  exact fun p => out (p.trans (n u ⟨j,e,s⟩))

end FrontierResearch.Protect
