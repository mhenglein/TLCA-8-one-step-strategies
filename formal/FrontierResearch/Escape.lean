import FrontierResearch.Cofinal

/-! A directed merge away from terminal strongly connected components.
This is a finite extension theorem, not a decision procedure for escape. -/
namespace FrontierResearch.Escape
open Cofinal
variable {α : Type} (g : System α) {p q : Table α} {x y t z w : α}

/-- Every descendant has a further reduct from which it cannot return. -/
def Escapes (x : α) := ∀ u, g.Red x u → ∃ v, g.Red u v ∧ ¬ g.Red v u

theorem avoid (p : Table α) (away : Escapes g x) (h : g.Red x y) :
    ∃ z, g.Red y z ∧ ∀ a b, Fixed p a b → ¬ g.Red z a := by
  induction p generalizing y with
  | nil => exact ⟨y,.nil _,by simp [Fixed]⟩
  | cons e p ih =>
    obtain ⟨t,yt,k⟩ : ∃ t, g.Red y t ∧ ¬ g.Red t e.1 := by
      by_cases r : g.Red y e.1
      · obtain ⟨t,a,b⟩ := away _ (h.trans r)
        exact ⟨t,r.trans a,b⟩
      · exact ⟨_,.nil _,r⟩
    obtain ⟨u,tu,m⟩ := ih (h.trans yt)
    refine ⟨u,yt.trans tu,?_⟩
    intro a b e r
    rcases List.mem_cons.mp e with eq|i
    · exact k ((congrArg Prod.fst eq) ▸ tu.trans r)
    · exact m _ _ i r

theorem common (hp : g.Safe p) (away : Escapes g x)
    (h : ∃ d, g.Red x d ∧ g.Red y d) :
    ∃ w, Path (g.Allows p) x w ∧ Path (g.Allows p) y w := by
  obtain ⟨d,xd,yd⟩ := h
  obtain ⟨t,dt,free⟩ := avoid g p away xd
  obtain ⟨u,xu,tu⟩ := g.relative (g.reachDev hp) (xd.trans dt)
  obtain ⟨v,yv,tv⟩ := g.relative (g.reachDev hp) (yd.trans dt)
  obtain ⟨w,uw,vw⟩ := g.join tu tv
  have lift : ∀ a, g.Red t a → g.Red a w → Path (g.Allows p) a w := by
    clear uw vw
    intro a ta r
    induction r with
    | nil => exact .nil _
    | cons e _ ih =>
      exact .cons ⟨e,fun b m => (free _ b m ta).elim⟩ (ih (ta.trans (.one e)))
  exact ⟨w,xu.trans (lift _ tu uw),yv.trans (lift _ tv vw)⟩

/-- All additions point to one common endpoint. The new sources are
outside its protected descendant cone. -/
structure Routes (p q : Table α) (t z : α) : Prop where
  sub : p ⊆ q
  valid : g.Valid q
  paths : ∀ a, System.Fresh p q a → ¬ g.Red t a ∧ Path (Fixed q) a z

theorem prepend (h : Routes g p q t z) (e : g.Allows p x y)
    (yz : Path (Fixed q) y z) (out : ¬ g.Red t x) :
    ∃ r, q ⊆ r ∧ Routes g p r t z ∧ Path (Fixed r) x z := by
  by_cases fresh : System.Fresh p q x
  · exact ⟨q,List.Subset.refl _,h,(h.paths _ fresh).2⟩
  by_cases old : ∃ v, Fixed p x v
  · obtain ⟨v,m⟩ := old
    exact ⟨q,List.Subset.refl _,h,.cons (e.2 _ m ▸ (show Fixed q x v from h.sub m)) yz⟩
  have free : Free q x := fun v m => fresh ⟨v,m,fun u => old ⟨v,u⟩⟩
  have incl : q ⊆ (x,y) :: q := fun _ m => List.mem_cons_of_mem _ m
  have r : Path (Fixed ((x,y)::q)) x z := .cons List.mem_cons_self (yz.map fun _ _ m => incl m)
  refine ⟨_,incl,⟨h.sub.trans incl,g.add h.valid free e.1,?_⟩,r⟩
  rintro u ⟨v,m,b⟩
  rcases List.mem_cons.mp m with eq|i
  · cases Prod.mk.inj eq with
    | intro a c => subst u; exact ⟨out,r⟩
  · have pth := h.paths u ⟨v,i,b⟩
    exact ⟨pth.1,pth.2.map fun _ _ m => incl m⟩

/-- Stop as soon as a path enters the protected cone. -/
theorem enter (hp : g.Valid p) (r : Path (g.Allows p) x w) (hit : g.Red t w) :
    ∃ q z, g.Red t z ∧ Routes g p q t z ∧ Path (Fixed q) x z := by
  induction r with
  | nil =>
    exact ⟨p,_,hit,⟨List.Subset.refl _,hp,fun _ ⟨_,m,k⟩ => (k m).elim⟩,.nil _⟩
  | @cons a b c e _ ih =>
    by_cases h : g.Red t a
    · exact ⟨p,_,h,⟨List.Subset.refl _,hp,fun _ ⟨_,m,k⟩ => (k m).elim⟩,.nil _⟩
    obtain ⟨q,z,tz,l,u⟩ := ih hit
    obtain ⟨v,_,j,o⟩ := prepend g l e u h
    exact ⟨v,z,tz,j,o⟩

theorem attach (h : Routes g p q t z) (r : Path (g.Allows p) x w)
    (wz : Path (Fixed q) w z) (out : ¬ g.Red t w) :
    ∃ v, q ⊆ v ∧ Routes g p v t z ∧ Path (Fixed v) x z := by
  induction r with
  | nil => exact ⟨q,List.Subset.refl _,h,wz⟩
  | cons e a ih =>
    obtain ⟨l,ql,b,yz⟩ := ih wz out
    have k := a.map (fun _ _ d => d.1)
    obtain ⟨v,lv,u,xz⟩ := prepend g b e yz (fun r => out (r.trans (.cons e.1 k)))
    exact ⟨v,ql.trans lv,u,xz⟩

theorem extend (hp : g.Valid p) (hs : g.Safe p) (away : Escapes g x)
    (h : ∃ d, g.Red x d ∧ g.Red y d) :
    ∃ q, p ⊆ q ∧ g.Valid q ∧ g.Safe q ∧
      ∃ z, Path (Fixed q) x z ∧ Path (Fixed q) y z := by
  obtain ⟨w,xw,yw⟩ := common g hs away h
  obtain ⟨t,wt,out⟩ := away w (xw.map fun _ _ e => e.1)
  obtain ⟨u,wu,tu⟩ := g.relative (g.reachDev hs) wt
  obtain ⟨q,z,tz,b,wz⟩ := enter g hp wu tu
  obtain ⟨l,ql,c,xz⟩ := attach g b xw wz out
  obtain ⟨v,lv,a,yz⟩ := attach g c yw (wz.map fun _ _ m => ql m) out
  have safe := g.preserve (t := t) hs a.valid (fun u e =>
    ⟨(a.paths u e).1,z,(a.paths u e).2,tz⟩)
  exact ⟨v,a.sub,a.valid,safe,z,xz.map fun _ _ m => lv m,yz⟩


/-- A finite request has a witness even if no test can tell which of
the two hypotheses applies. At a singleton sink the endpoint is forced. -/
def Simple (x : α) := Escapes g x ∨ ∃ t, g.Red x t ∧ ∀ u, g.Red t u → u = t

def Merge (p q : Table α) (x y : α) :=
  p ⊆ q ∧ g.Valid q ∧ g.Safe q ∧ ∃ z, Path (Fixed q) x z ∧ Path (Fixed q) y z

theorem merge (hp : g.Valid p) (hs : g.Safe p) (caseX : Simple g x)
    (h : ∃ d, g.Red x d ∧ g.Red y d) : ∃ q, Merge g p q x y := by
  rcases caseX with away | ⟨t,xt,sink⟩
  · exact extend g hp hs away h
  obtain ⟨d,xd,yd⟩ := h
  obtain ⟨u,du,tu⟩ := g.join xd xt
  have yt : g.Red y t := sink u tu ▸ yd.trans du
  obtain ⟨a,xa,ta⟩ := g.relative (g.reachDev hs) xt
  obtain ⟨q,pq,v,⟨w,xw,tw⟩,fresh⟩ := g.install hp xa ta
  have safe := g.preserve hs v fresh
  obtain ⟨b,yb,tb⟩ := g.relative (g.reachDev safe) yt
  obtain ⟨r,qr,j,⟨z,yz,tz⟩,new⟩ := g.install v yb tb
  exact ⟨r,pq.trans qr,j,g.preserve safe j new,t,
    sink w tw ▸ (xw.map fun _ _ m => qr m),sink z tz ▸ yz⟩

end FrontierResearch.Escape
