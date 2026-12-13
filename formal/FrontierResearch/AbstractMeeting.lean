import FrontierResearch.Abstract

/-! The meeting proof separates the finite and infinite descendant cases. -/
namespace FrontierResearch.Rewriting.Space
open Cofinal Eff
variable {α : Type} [Numbered α] [DecidableEq α] (s : Space α)
  {x y c d : α} {f : α → α}

section
omit [DecidableEq α]

theorem convert (r : s.Red x y) : s.Conv x y := r.map fun _ _ e => .inl e

theorem returns (h : s.Center c) (r : s.Red c y) : code c ≤ code y ∧ s.Red y c := by
  obtain ⟨l,m,p⟩ := h
  have n := r.snocInd (motive := fun x => x ∈ l) m (fun _ _ _ h e => (p _ h).2.1 _ e)
  exact ⟨(p _ n).1,(p _ n).2.2⟩

theorem reaches (cr : s.Church) (h : s.Center c) (p : s.Conv x c) : s.Red x c := by
  obtain ⟨z,u,v⟩ := cr p
  exact u.trans (s.returns h v).2

theorem unique (cr : s.Church) (h : s.Center c) (k : s.Center d) (p : s.Conv c d) : c = d :=
  Numbered.inj (Nat.le_antisymm (s.returns h (s.reaches cr k p)).1
    (s.returns k (s.reaches cr h (s.graph.reverse p))).1)

end

theorem recurring (l : List α) (x : α) (h : ∀ y, s.Red x y → y ∈ l) :
    ∃ t, s.Red x t ∧ ∀ y, s.Red t y → s.Red y t := by
  by_cases bad : ∃ y, s.Red x y ∧ ¬ s.Red y x
  · obtain ⟨y,p,k⟩ := bad
    obtain ⟨t,r,m⟩ := recurring (l.erase x) y fun z yz =>
      (List.mem_erase_of_ne (show z ≠ x from fun e => k (e ▸ yz))).mpr (h _ (p.trans yz))
    exact ⟨t,p.trans r,m⟩
  · exact ⟨x,.nil _,fun v r => Classical.byContradiction fun e => bad ⟨_,r,e⟩⟩
termination_by l.length
decreasing_by
  have m := h x (.nil _)
  rw [List.length_erase_of_mem m]
  have := List.length_pos_of_mem m
  omega

theorem centerOrLarge (x : α) (k : Nat) :
    (∃ c, s.Red x c ∧ s.Center c) ∨ ∃ z, s.Red x z ∧ k < code z := by
  by_cases large : ∃ z, s.Red x z ∧ k < code z
  · exact .inr large
  left
  classical
  let l := (List.range (k+1)).map fun i => Classical.choose (s.onto i)
  have mem (v) (h : s.Red x v) : v ∈ l := List.mem_map.mpr
    ⟨code v,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_not_lt fun e => large ⟨v,h,e⟩)),
      Numbered.inj (Classical.choose_spec (s.onto _))⟩
  obtain ⟨t,r,again⟩ := s.recurring l x mem
  obtain ⟨c,p,least⟩ := s.graph.least (s.Red t) (.nil t)
  let m := l.filter fun y => decide (s.Red t y)
  have eq (v) : v ∈ m ↔ s.Red t v := by
    simp only [m,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun tv => ⟨mem v (r.trans tv),tv⟩⟩
  refine ⟨c,r.trans p,m,(eq c).mpr p,?_⟩
  intro v h
  have tv := (eq _).mp h
  exact ⟨least _ tv,fun u e => (eq _).mpr (tv.trans (.one e)),(again v tv).trans p⟩

omit [Numbered α] [DecidableEq α] in
theorem plus (f : α → α) (x : α) (i j : Nat) :
    System.iterate f x (i+j) = System.iterate f (System.iterate f x i) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg f ih

omit [DecidableEq α] in
theorem suffix (h : s.Enumerates f) (x : α) :
    ∃ k, ∀ y, s.Conv x y → k < code y → Hits f x y := by
  obtain ⟨t,_,vis⟩ := h x
  obtain ⟨n,r⟩ := vis x (.nil _)
  have bounded (m : Nat) : ∃ k, ∀ i, i < m → code (System.iterate f t i) ≤ k := by
    induction m with
    | zero => exact ⟨0,by intro i e; omega⟩
    | succ m ih =>
      obtain ⟨k,b⟩ := ih
      refine ⟨max k (code (System.iterate f t m)),?_⟩
      intro i e
      rcases Nat.lt_succ_iff_lt_or_eq.mp e with e|rfl
      · exact Nat.le_trans (b _ e) (Nat.le_max_left _ _)
      · exact Nat.le_max_right _ _
  obtain ⟨k,b⟩ := bounded n
  refine ⟨k,?_⟩
  intro y p high
  obtain ⟨i,j⟩ := vis y p
  have ni : n ≤ i := Nat.le_of_not_lt fun e => Nat.not_lt_of_ge (b i e) (j.symm ▸ high)
  exact ⟨i-n,by rw [← r,← plus,Nat.add_sub_of_le ni,j]⟩

theorem correct (e : s.first x = some c) : s.Step x c ∧ s.Center c :=
  ⟨List.mem_of_find?_eq_some e,(s.test c).sound _
    (List.find?_some (p := fun y => (s.test y).test (code x)) e)⟩

theorem legal (edge : ∀ v, s.graph.edge v (f v)) (x) : s.graph.edge x (s.meeting f x) := by
  unfold meeting
  cases e : s.first x with
  | none => exact edge _
  | some c => exact .inl (s.correct e).1

theorem trace (edge : ∀ v, s.graph.edge v (f v)) (n : Nat) :
    (s.Conv x (System.iterate f x n) ∧ Hits (s.meeting f) x (System.iterate f x n)) ∨
      ∃ c, s.Conv x c ∧ s.Center c ∧ Hits (s.meeting f) x c := by
  induction n with
  | zero => exact .inl ⟨.nil _,0,rfl⟩
  | succ n ih =>
    rcases ih with ⟨p,m,r⟩|h
    · let v := System.iterate f x n
      cases e : s.first v with
      | none =>
        exact .inl ⟨p.trans (.one (edge _)),m+1,by rw [System.iterate,r]; exact
          (show s.meeting f v = f v by simp [meeting,e])⟩
      | some c =>
        have t := s.correct e
        exact .inr ⟨c,p.trans (.one (.inl t.1)),t.2,m+1,by rw [System.iterate,r]; exact
          (show s.meeting f v = c by simp [meeting,e])⟩
    · exact .inr h


theorem hitsCenter (edge : ∀ v, s.graph.edge v (f v)) (h : s.Enumerates f)
    (cr : s.Church) (fresh : s.Fresh) (xc : s.Conv x c) (hc : s.Center c) :
    Hits (s.meeting f) x c := by
  obtain ⟨k,tail⟩ := s.suffix h x
  obtain ⟨m,passes⟩ := (s.test c).full hc
  obtain ⟨w,e,_⟩ := fresh (max k m)
  obtain ⟨wc,high⟩ := e c
  obtain ⟨n,eq⟩ := tail (w c) (xc.trans (.one (.inr wc))) (by omega)
  have finish {d} (p : s.Conv x d) (hd : s.Center d) (hit : Hits (s.meeting f) x d) :
      Hits (s.meeting f) x c :=
    s.unique cr hd hc ((s.graph.reverse p).trans xc) ▸ hit
  rcases s.trace (x := x) edge n with ⟨p,j,r⟩|⟨_,p,hd,v⟩
  · rw [eq] at p r
    cases a : s.first (w c) with
    | none => exact (List.find?_eq_none.mp a c wc (passes _ (by omega))).elim
    | some d =>
      have q := s.correct a
      apply finish (p.trans (.one (.inl q.1))) q.2
      exact ⟨j+1,by rw [System.iterate,r]; simp [meeting,a]⟩
  · exact finish p hd v

def Meets (g : α → α) := ∀ x y, s.Conv x y →
  ∃ z, Hits g x z ∧ Hits g y z ∧ s.Red x z ∧ s.Red y z

theorem meet (edge : ∀ v, s.graph.edge v (f v)) (h : s.Enumerates f)
    (cr : s.Church) (fresh : s.Fresh) : s.Meets (s.meeting f) := by
  intro x y p
  by_cases center : ∃ c, s.Conv x c ∧ s.Center c
  · obtain ⟨c,xc,hc⟩ := center
    have yc := (s.graph.reverse p).trans xc
    exact ⟨c,s.hitsCenter edge h cr fresh xc hc,s.hitsCenter edge h cr fresh yc hc,
      s.reaches cr hc xc,s.reaches cr hc yc⟩
  obtain ⟨d,u,v⟩ := cr p
  obtain ⟨k,l⟩ := s.suffix h x
  obtain ⟨m,r⟩ := s.suffix h y
  rcases s.centerOrLarge d (max k m) with ⟨c,t,a⟩|⟨z,t,high⟩
  · exact (center ⟨c,s.convert (u.trans t),a⟩).elim
  have xz := u.trans t
  have yz := v.trans t
  obtain ⟨i,e⟩ := l z (s.convert xz) (by omega)
  obtain ⟨j,b⟩ := r z (s.convert yz) (by omega)
  refine ⟨z,?_,?_,xz,yz⟩
  · rcases s.trace (x := x) edge i with ⟨_,h⟩|⟨c,g,a,_⟩
    · exact e ▸ h
    · exact (center ⟨c,g,a⟩).elim
  · rcases s.trace (x := y) edge j with ⟨_,h⟩|⟨c,g,a,_⟩
    · exact b ▸ h
    · exact (center ⟨c,p.trans g,a⟩).elim

/-- Confluence plus fresh predecessors suffices. No development is used. -/
theorem joining (cr : s.Church) (fresh : s.Fresh) :
    ∃ g, Total g ∧ (∀ x, s.graph.edge x (g x)) ∧ s.Meets g := by
  have room := s.room fresh
  have e := s.graph.edgeE s.vertices room
  have f := s.ranked.successor room s.covered (C.id α)
  exact ⟨_,total s.onto (s.program f),s.legal e,
    s.meet e (s.graph.enumerates s.vertices room) cr fresh⟩

end FrontierResearch.Rewriting.Space
