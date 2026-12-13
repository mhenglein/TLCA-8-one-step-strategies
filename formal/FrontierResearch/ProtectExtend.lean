import FrontierResearch.ProtectInstall

/-! Finite extensions can be localized to the requested class. -/
namespace FrontierResearch.Protect
open Cofinal Escape DirectedReturn
variable {α : Type} (g : System α) {x y z : α} {p q : Table α}

def Local (p q : Table α) (x : α) := ∀ u, System.Fresh p q u → Same g x u
def Collected (q : Table α) (x z : α) :=
  ∀ u v, Fixed q u v → Same g x u → Path (Fixed q) u z

theorem finish (sub : p ⊆ q) (v : g.Valid q) (s : g.Safe q)
    (near : Local g p q x) (all : Collected g q x z)
    (xz : Path (Fixed q) x z) (yz : Path (Fixed q) y z) (dz : g.Red (g.dev x) z) :
    ∃ k, (p ⊆ k ∧ g.Valid k ∧ g.Safe k ∧ g.Done k x) ∧ Local g p k x ∧
      Collected g k x z ∧ Path (Fixed k) x z ∧ Path (Fixed k) y z := by
  by_cases has : g.next x = [] ∨ ∃ j, Fixed q x j
  · exact ⟨q,⟨sub,v,s,has,z,xz,dz⟩,near,all,xz,yz⟩
  cases xz with
  | cons e _ => exact (has (.inr ⟨_,e⟩)).elim
  | nil =>
    cases e : g.next x with
    | nil => exact (has (.inl e)).elim
    | cons b _ =>
      have edge : g.Edge x b := by simp [System.Edge,e]
      have sub' : q ⊆ (x,b) :: q := fun _ h => List.mem_cons_of_mem _ h
      have free : Free q x := fun _ h => has (.inr ⟨_,h⟩)
      refine ⟨_,⟨sub.trans sub',g.add v free edge,g.emptyCase s dz,
        .inr ⟨b,List.mem_cons_self⟩,x,.nil _,dz⟩,?_,?_,.nil _,yz.map fun _ _ m => sub' m⟩
      · rintro u ⟨j,m,k⟩
        rcases List.mem_cons.mp m with eq|h
        · cases Prod.mk.inj eq
          subst_vars
          exact refl _ _
        exact near u ⟨_,h,k⟩
      · intro u j m a
        rcases List.mem_cons.mp m with eq|h
        · cases Prod.mk.inj eq
          subst_vars
          exact .nil _
        exact (all _ _ h a).map fun _ _ e => sub' e

theorem collect (hp : g.Valid p) (hs : g.Safe p) (ok : Ready g p x) (xy : Same g x y) :
    ∃ k z, (p ⊆ k ∧ g.Valid k ∧ g.Safe k ∧ g.Done k x) ∧ Local g p k x ∧
      Collected g k x z ∧ Path (Fixed k) x z ∧ Path (Fixed k) y z := by
  let l := x :: y :: p.map Prod.fst
  obtain ⟨w,dw,paths⟩ := many g hp hs ok l
  obtain ⟨q,z,b,s,wz,r⟩ := installList g hp hs l paths
  have dz := dw.trans wz
  have xz := r x List.mem_cons_self (refl g x)
  have yz := r y (.tail _ (.head _)) xy
  have near : Local g p q x := by
    intro u m
    exact ⟨z,(g.develops x).trans dz,(b.paths u m).map fun _ _ e => (b.valid _ _ e).1⟩
  have all : Collected g q x z := by
    intro u j m xu
    by_cases old : Fixed p u j
    · exact r u (.tail _ (.tail _ (List.mem_map.mpr ⟨(u,j),old,rfl⟩))) xu
    exact b.paths u ⟨_,m,old⟩
  obtain ⟨k,h⟩ := finish g b.sub b.valid s near all xz yz dz
  exact ⟨k,z,h⟩

/-- When an exception is witnessed, use a cofinal extension restricted
to the affected class. The filter is used in the existence proof only. -/
theorem localExtension (hp : g.Valid p) (hs : g.Safe p) (x : α) :
    ∃ k, (p ⊆ k ∧ g.Valid k ∧ g.Safe k ∧ g.Done k x) ∧ Local g p k x := by
  classical
  obtain ⟨q,pq,v,s,⟨h,z,xz,dz⟩⟩ := g.extend hp hs x
  let k := q.filter fun e => decide (Same g x e.1 ∨ e ∈ p)
  have sel (a b) : Fixed k a b ↔ Fixed q a b ∧ (Same g x a ∨ Fixed p a b) := by
    simp [Fixed,k]
  have pk : p ⊆ k := by
    rintro ⟨a,b⟩ h
    exact (sel _ _).mpr ⟨pq h,.inr h⟩
  have kq : k ⊆ q := by
    rintro ⟨a,b⟩ e
    exact ((sel a b).mp e).1
  have keep : ∀ u v, Fixed q u v → Same g x u → Fixed k u v :=
    fun a b m r => (sel _ _).mpr ⟨m,.inl r⟩
  have sk : g.Safe k := by
    intro u j e
    obtain ⟨w,r,d⟩ := s _ _ (kq e)
    exact ⟨_,r.map (fun _ _ a => ⟨a.1,fun _ m => a.2 _ (kq m)⟩),d⟩
  have vk : g.Valid k := fun u j e =>
    ⟨(v u j (kq e)).1,fun _ m => (v u j (kq e)).2 _ (kq m)⟩
  have xk : Path (Fixed k) x z := by
    apply xz.snocInd (motive := fun u => Path (Fixed k) x u) (.nil _)
    intro a b xa r e
    exact r.trans (.one (keep _ _ e (down g (xa.map fun _ _ m => (v _ _ m).1))))
  refine ⟨k,⟨pk,vk,sk,h.imp_right (fun ⟨_,m⟩ => ⟨_,keep _ _ m (refl _ _)⟩),z,xk,dz⟩,?_⟩
  rintro u ⟨b,m,k⟩
  exact ((sel u b).mp m).2.resolve_right k

end FrontierResearch.Protect
