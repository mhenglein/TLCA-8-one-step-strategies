import FrontierResearch.Enumeration
import FrontierResearch.RedirectCore

/-! Redirect the enumeration successor only when a bounded check proves
that an immediate reduct is the least point of a finite terminal component. -/
namespace FrontierResearch
abbrev Converts := Cofinal.Path Enumeration.Change
namespace Joining
open Beta Strategy Enumeration Cofinal Diagonal

def Cert (c : Tm) (s : List Tm) :=
  c ∈ s ∧ ∀ v ∈ s, rank c ≤ rank v ∧ (∀ u ∈ steps v, u ∈ s) ∧ Multi v c

def Center (c : Tm) := ∃ s, Cert c s

def certTest (c : Tm) (s : List Tm) : Probe (Cert c s) :=
  (Probe.check (c ∈ s)).both (Probe.every
    (p := fun v => rank c ≤ rank v ∧ (∀ u ∈ steps v, u ∈ s) ∧ Multi v c) s fun v =>
      (Probe.check (rank c ≤ rank v)).both
        ((Probe.check (∀ u ∈ steps v, u ∈ s)).both
          ((paths syntaxCover StepList v c).iff ⟨ofPath,toPath⟩)))

def test (c : Tm) : Probe (Center c) :=
  Probe.someOf (p := Cert c) syntaxCover.lists (certTest c)

def redirect (x : Tm) := (steps x).find? fun c => (test c).test (rank x)

def redirected (e : Tm → Tm) (x : Tm) := (redirect x).getD (e x)

def C := redirected E

theorem redirect_ok {x c} (e : redirect x = some c) : Step x c ∧ Center c :=
  ⟨(mem_steps_iff_step _ _).mp (List.mem_of_find?_eq_some e),
   (test c).sound _ (List.find?_some (p := fun v => (test v).test (rank x)) e)⟩

theorem oneStep (x : Tm) : Step x (C x) ∨ Step (C x) x := by
  unfold C redirected
  cases h : redirect x with
  | none => exact Enumeration.oneStep x
  | some c => exact .inl (redirect_ok h).1

theorem reduct {c v} (h : Center c) (r : Multi c v) : rank c ≤ rank v ∧ Multi v c := by
  obtain ⟨s,cs,k⟩ := h
  have vs : v ∈ s := by
    induction r with
    | refl => exact cs
    | tail _ e ih => exact (k _ ih).2.1 _ ((mem_steps_iff_step _ _).mpr e)
  exact ⟨(k v vs).1,(k v vs).2.2⟩

theorem reaches {c x} (h : Center c) (p : Path graph.edge x c) : Multi x c := by
  obtain ⟨v,xv,cv⟩ := joined p
  exact Strategy.trans xv (reduct h cv).2

theorem unique {c d} (h : Center c) (k : Center d) (p : Path graph.edge c d) : c = d :=
  rank_inj (Nat.le_antisymm (reduct h (reaches k p)).1 (reduct k (reaches h (graph.reverse p))).1)

/-- A finite cone contains a point all of whose reducts can return.
When a return fails, descending removes at least the old point. -/
theorem recurrent (s : List Tm) (x : Tm) (h : ∀ v, Multi x v → v ∈ s) :
    ∃ t, Multi x t ∧ ∀ v, Multi t v → Multi v t := by
  by_cases bad : ∃ v, Multi x v ∧ ¬ Multi v x
  · obtain ⟨v,xv,k⟩ := bad
    have sub : ∀ w, Multi v w → w ∈ s.erase x := by
      intro w vw
      have ne : w ≠ x := fun e => k (e ▸ vw)
      exact (List.mem_erase_of_ne ne).mpr (h w (Strategy.trans xv vw))
    obtain ⟨t,vt,r⟩ := recurrent (s.erase x) v sub
    exact ⟨t,Strategy.trans xv vt,r⟩
  · exact ⟨x,.refl _,fun v xv => Classical.byContradiction fun k => bad ⟨v,xv,k⟩⟩
termination_by s.length
decreasing_by
  have m := h x (.refl _)
  rw [List.length_erase_of_mem m]
  have := List.length_pos_of_mem m
  omega

theorem finiteCase {d} (s : List Tm) (h : ∀ v, Multi d v → v ∈ s) :
    ∃ c, Multi d c ∧ Center c := by
  classical
  obtain ⟨t,dt,recurs⟩ := recurrent s d h
  obtain ⟨c,tc,small⟩ := graph.least (Multi t) (.refl t)
  let l := s.filter fun v => decide (Multi t v)
  have mem (v) : v ∈ l ↔ Multi t v := by
    simp only [l,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun tv => ⟨h v (Strategy.trans dt tv),tv⟩⟩
  refine ⟨c,Strategy.trans dt tc,l,(mem c).mpr tc,?_⟩
  intro v m
  have tv := (mem v).mp m
  exact ⟨small _ tv,fun u e => (mem u).mpr (.tail tv ((mem_steps_iff_step _ _).mp e)),
    Strategy.trans (recurs v tv) tc⟩

theorem infiniteCase {x d} (xd : Multi x d)
    (no : ¬ ∃ c, Path graph.edge x c ∧ Center c) (n : Nat) :
    ∃ v, Multi d v ∧ n < rank v := by
  apply Classical.byContradiction
  intro k
  have small (v) (dv : Multi d v) : rank v ≤ n := Nat.le_of_not_gt fun e => k ⟨v,dv,e⟩
  obtain ⟨c,dc,cert⟩ := finiteCase (d := d) ((List.range (n+1)).map TreeCode.inverse) (by
    intro v dv
    exact List.mem_map.mpr ⟨rank v,List.mem_range.mpr (Nat.lt_succ_of_le (small v dv)),
      TreeCode.inverse_encode v⟩)
  exact no ⟨c,converted (Strategy.trans xd dc),cert⟩


abbrev Visits (f : Tm → Tm) (x y : Tm) := ∃ n, System.iterate f x n = y

theorem progress {f : Tm → Tm} (edge : ∀ v, Change v (f v)) {x y} (r : Visits f x y) :
    Path graph.edge x y ∧ (Visits (redirected f) x y ∨
      ∃ c, Center c ∧ Path graph.edge x c ∧ Visits (redirected f) x c) := by
  obtain ⟨n,rfl⟩ := r
  induction n with
  | zero => exact ⟨.nil _,.inl ⟨0,rfl⟩⟩
  | succ n ih =>
    let v := System.iterate f x n
    have path := ih.1
    refine ⟨path.trans (.one (edge v)),?_⟩
    rcases ih.2 with ⟨k,h⟩ | reached
    · change System.iterate (redirected f) x k = v at h
      cases e : redirect v with
      | none =>
        left
        exact ⟨k+1,by rw [System.iterate,h]; change redirected f v = f v; simp [redirected,e]⟩
      | some c =>
        obtain ⟨vc,hc⟩ := redirect_ok e
        exact .inr ⟨c,hc,path.trans (.one (.inl vc)),k+1,by rw [System.iterate,h]; simp [redirected,e]⟩
    · exact .inr reached

/-- Both versions use the same proof. The domain is stable under reduction
and supplies arbitrarily large wrappers. -/
structure Domain (f : Tm → Tm) (P : Tm → Prop) : Prop where
  edge : ∀ x, Change x (f x)
  reduce : ∀ {x y}, P x → Multi x y → P y
  wrapping : ∀ k x, P x → P (wrap k x)
  cover : ∀ x, P x → ∃ s, ∀ y, P y ∧ Converts x y → Visits f s y

variable {f : Tm → Tm} {P : Tm → Prop}

theorem Domain.enough (d : Domain f P) {x} (hx : P x) :
    ∃ b, ∀ y, P y ∧ Converts x y → b < rank y → Visits f x y :=
  RedirectCore.suffixFor f rank (P := fun y => P y ∧ Converts x y) ⟨hx,.nil x⟩ (d.cover x hx)

theorem hits (D : Domain f P) {x c} (hx : P x) (p : Path graph.edge x c) (hc : Center c) :
    Visits (redirected f) x c := by
  obtain ⟨b,suf⟩ := D.enough hx
  obtain ⟨k,ok⟩ := (test c).full hc
  let w := wrap (max k b) c
  have wc : Step w c := unwrap _ _
  have high : max k b < rank w := wide _ _
  have cls : Path graph.edge x w := p.trans (.one (.inr wc))
  have r := suf w ⟨D.wrapping _ _ (D.reduce hx (reaches hc p)),cls⟩ (by omega)
  rcases (progress D.edge r).2 with ⟨m,hit⟩ | ⟨d,hd,pd,q⟩
  · cases e : redirect w with
    | none =>
      exact (List.find?_eq_none.mp e c ((mem_steps_iff_step _ _).mpr wc)
        (ok (rank w) (by omega))).elim
    | some d =>
      obtain ⟨wd,hd⟩ := redirect_ok e
      have eq := unique hd hc (.cons (.inr wd) (.one (.inl wc)))
      exact ⟨m+1,by rw [System.iterate,hit]; simp [redirected,e,eq]⟩
  · exact unique hd hc ((graph.reverse pd).trans p) ▸ q

theorem meet (D : Domain f P) {x y} (hx : P x) (hy : P y) (p : Path graph.edge x y) :
    ∃ z, Visits (redirected f) x z ∧ Visits (redirected f) y z ∧ Multi x z ∧ Multi y z := by
  by_cases existsCenter : ∃ c, Path graph.edge x c ∧ Center c
  · obtain ⟨c,xc,hc⟩ := existsCenter
    have yc := (graph.reverse p).trans xc
    exact ⟨c,hits D hx xc hc,hits D hy yc hc,reaches hc xc,reaches hc yc⟩
  · obtain ⟨d,xd,yd⟩ := joined p
    obtain ⟨k,u⟩ := D.enough hx
    obtain ⟨l,v⟩ := D.enough hy
    obtain ⟨z,dz,high⟩ := infiniteCase xd existsCenter (max k l)
    have xz := Strategy.trans xd dz
    have yz := Strategy.trans yd dz
    have r := u z ⟨D.reduce hx xz,converted xz⟩ (by omega)
    have s := v z ⟨D.reduce hy yz,converted yz⟩ (by omega)
    refine ⟨z,?_,?_,xz,yz⟩
    · exact (progress D.edge r).2.resolve_right fun ⟨c,hc,xc,_⟩ => existsCenter ⟨c,xc,hc⟩
    · exact (progress D.edge s).2.resolve_right fun ⟨c,hc,yc,_⟩ => existsCenter ⟨c,p.trans yc,hc⟩

theorem allTerms : Domain E (fun _ => True) where
  edge := Enumeration.oneStep
  reduce := fun _ _ => trivial
  wrapping := fun _ _ _ => trivial
  cover x _ := by
    obtain ⟨s,_,h⟩ := enumerates x
    exact ⟨s,fun y k => h y k.2⟩

theorem churchRosser {x y} (h : Path graph.edge x y) :
    ∃ m n z, System.iterate C x m = z ∧ System.iterate C y n = z ∧
      Multi x z ∧ Multi y z := by
  obtain ⟨z,⟨m,a⟩,⟨n,b⟩,u,v⟩ := meet allTerms trivial trivial h
  exact ⟨m,n,z,a,b,u,v⟩

end Joining
end FrontierResearch
