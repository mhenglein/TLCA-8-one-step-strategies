import FrontierResearch.Enumeration
import FrontierResearch.RedirectCore

/-! Redirect the enumeration successor only when a bounded check proves
that an immediate reduct is the least point of a finite terminal component. -/
namespace FrontierResearch.Joining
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

def C (x : Tm) := (redirect x).getD (E x)

theorem redirect_ok {x c} (e : redirect x = some c) : Step x c ∧ Center c :=
  ⟨(mem_steps_iff_step _ _).mp (List.mem_of_find?_eq_some e),
   (test c).sound _ (List.find?_some (p := fun v => (test v).test (rank x)) e)⟩

theorem oneStep (x : Tm) : Step x (C x) ∨ Step (C x) x := by
  unfold C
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
  obtain ⟨c,dc,cert⟩ := finiteCase (d := d) ((List.range (n+1)).map decode) (by
    intro v dv
    exact List.mem_map.mpr ⟨rank v,List.mem_range.mpr (Nat.lt_succ_of_le (small v dv)),
      (number v).property.1⟩)
  exact no ⟨c,converted (Strategy.trans xd dc),cert⟩


abbrev Visits (f : Tm → Tm) (x y : Tm) := ∃ n, System.iterate f x n = y

theorem progress {x y} (r : Visits E x y) :
    Path graph.edge x y ∧ (Visits C x y ∨
      ∃ c, Center c ∧ Path graph.edge x c ∧ Visits C x c) := by
  obtain ⟨n,rfl⟩ := r
  induction n with
  | zero => exact ⟨.nil _,.inl ⟨0,rfl⟩⟩
  | succ n ih =>
    let v := System.iterate E x n
    have path := ih.1
    refine ⟨path.trans (.one (Enumeration.oneStep v)),?_⟩
    rcases ih.2 with ⟨k,h⟩ | reached
    · change System.iterate C x k = v at h
      cases e : redirect v with
      | none =>
        left
        exact ⟨k+1,by rw [System.iterate,h]; change C v = E v; simp [C,e]⟩
      | some c =>
        obtain ⟨vc,hc⟩ := redirect_ok e
        exact .inr ⟨c,hc,path.trans (.one (.inl vc)),k+1,by rw [System.iterate,h]; simp [C,e]⟩
    · exact .inr reached

def Suffixes := ∀ x, ∃ b, ∀ y, Join x y → b < rank y → Visits E x y

theorem hits (suffixes : Suffixes) {x c} (p : Path graph.edge x c) (hc : Center c) :
    Visits C x c := by
  obtain ⟨b,suf⟩ := suffixes x
  obtain ⟨k,ok⟩ := (test c).full hc
  let w := wrap (max k b) c
  have wc : Step w c := unwrap _ _
  have high : max k b < rank w := wide _ _
  have cls : Path graph.edge x w := p.trans (.one (.inr wc))
  have r := suf w (joined cls) (by omega)
  rcases (progress r).2 with ⟨m,hit⟩ | ⟨d,hd,pd,q⟩
  · cases e : redirect w with
    | none =>
      exact (List.find?_eq_none.mp e c ((mem_steps_iff_step _ _).mpr wc)
        (ok (rank w) (by omega))).elim
    | some d =>
      obtain ⟨wd,hd⟩ := redirect_ok e
      have eq := unique hd hc (.cons (.inr wd) (.one (.inl wc)))
      exact ⟨m+1,by rw [System.iterate,hit]; simp [C,e,eq]⟩
  · exact unique hd hc ((graph.reverse pd).trans p) ▸ q

theorem meet (suffixes : Suffixes) {x y} (p : Path graph.edge x y) :
    ∃ z, Visits C x z ∧ Visits C y z ∧ Multi x z ∧ Multi y z := by
  by_cases existsCenter : ∃ c, Path graph.edge x c ∧ Center c
  · obtain ⟨c,xc,hc⟩ := existsCenter
    have yc := (graph.reverse p).trans xc
    exact ⟨c,hits suffixes xc hc,hits suffixes yc hc,reaches hc xc,reaches hc yc⟩
  · obtain ⟨d,xd,yd⟩ := joined p
    obtain ⟨k,u⟩ := suffixes x
    obtain ⟨l,v⟩ := suffixes y
    obtain ⟨z,dz,high⟩ := infiniteCase xd existsCenter (max k l)
    have xz := Strategy.trans xd dz
    have yz := Strategy.trans yd dz
    have r := u z ⟨z,xz,.refl _⟩ (by omega)
    have s := v z ⟨z,yz,.refl _⟩ (by omega)
    refine ⟨z,?_,?_,xz,yz⟩
    · exact (progress r).2.resolve_right fun ⟨c,hc,xc,_⟩ => existsCenter ⟨c,xc,hc⟩
    · exact (progress s).2.resolve_right fun ⟨c,hc,yc,_⟩ => existsCenter ⟨c,p.trans yc,hc⟩

theorem suffixes : Suffixes := RedirectCore.suffix E rank byJoin

theorem churchRosser {x y} (h : Path graph.edge x y) :
    ∃ m n z, System.iterate C x m = z ∧ System.iterate C y n = z ∧
      Multi x z ∧ Multi y z := by
  obtain ⟨z,⟨m,a⟩,⟨n,b⟩,u,v⟩ := meet suffixes h
  exact ⟨m,n,z,a,b,u,v⟩

end FrontierResearch.Joining
