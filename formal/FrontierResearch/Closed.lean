import FrontierResearch.Joining

/-!
  Closed-domain checks for the full one-step strategies.

  The unrestricted enumeration and joining functions can leave the closed
  terms: an erasing expansion has a free argument.  This file proves that
  fact for the published functions and supplies a second construction whose
  graph contains only conversion edges between closed terms.
-/

namespace FrontierResearch.ClosedVariants

open Beta Tm Strategy Cofinal Enumeration Diagonal

/- The root release defines this abbreviation in its aggregate module.  Keep
   this supplement importable without creating an aggregate-module cycle. -/
abbrev Converts (x y : Tm) := Path graph.edge x y

/-! An erasing expansion can contain a free variable even when its reduct is
closed.  Arbitrarily large expansions of this kind occur on every
enumeration orbit. -/
theorem openExpansion (x : Tm) (k : Nat) :
    ∃ y, Step y x ∧ k < rank y ∧ ¬ Closed y := by
  let a := app (var 0) (pad k)
  let y := app (lam (ren Nat.succ x)) a
  have red : beta (ren Nat.succ x) a = x := by
    rw [beta,sr]
    exact sid x
  refine ⟨y,(congrArg (Step y) red).mp (Step.root _ _),?_,?_⟩
  · have len : k ≤ size (pad k) := by
      clear red
      induction k with
      | zero => exact Nat.zero_le _
      | succ n ih => exact Nat.succ_le_succ ih
    apply Nat.lt_of_le_of_lt _ (number y).property.2
    change k ≤ size (lam (ren Nat.succ x)) + (1 + size (pad k) + 1) + 1
    omega
  · intro h
    exact (Nat.lt_irrefl 0) h.2.1

theorem visitsOpen (x : Tm) : ∃ n, ¬ Closed (System.iterate E x n) := by
  obtain ⟨b,h⟩ := Joining.suffixes x
  obtain ⟨y,r,k,o⟩ := openExpansion x b
  obtain ⟨n,e⟩ := h y ⟨x,.refl _,.tail (.refl _) r⟩ k
  exact ⟨n, e.symm ▸ o⟩

theorem notClosedMap : ¬ ∀ t, Closed t → Closed (E t) := by
  intro preserve
  have all (n : Nat) : Closed (System.iterate E B n) := by
    induction n with
    | zero => exact closedB
    | succ n ih => exact preserve _ ih
  obtain ⟨n,bad⟩ := visitsOpen B
  exact bad (all n)

open Boxes Joining

/-! Along the growing tail, every beta reduction strictly increases size. -/
theorem growsAlong {x y} (h : Multi x y) (r : Multi (N 0) x) : size x ≤ size y := by
  induction h with
  | refl => exact Nat.le_refl _
  | @tail b c h s ih =>
    obtain ⟨j,e⟩ := Boxes.reduct (i := 0) (k := 0) (Strategy.trans r h)
    have bigger : size b < size c := by
      subst b
      rw [Boxes.move s]
      change size (tail 0 j) < 1 + size (tail 0 j) + 1
      omega
    exact Nat.le_trans ih (Nat.le_of_lt bigger)

theorem noCenterB {c} (p : Converts B c) : ¬ Center c := by
  intro hc
  obtain ⟨w,rfl,hw⟩ := unLam (reaches hc p)
  obtain ⟨i,rfl⟩ := Boxes.reduct (i := 0) (k := 0) hw
  have next : Step (tail 0 i) (tail 0 (i+1)) :=
    (mem_steps_iff_step _ _).mp (by rw [only]; exact List.mem_cons_self)
  obtain ⟨w,h,j⟩ := unLam (Joining.reduct hc (.tail (.refl _) (.lam next))).2
  have eq := Tm.lam.inj h
  subst w
  have absurd := growsAlong j (tailReach (i+1))
  change 1 + size (tail 0 i) + 1 ≤ size (tail 0 i) at absurd
  omega

theorem notClosedMapC : ¬ ∀ t, Closed t → Closed (C t) := by
  intro preserve
  obtain ⟨n,bad⟩ := visitsOpen B
  rcases (progress (x := B) (y := System.iterate E B n) ⟨n,rfl⟩).2 with ⟨m,e⟩ | ⟨c,hc,p,_⟩
  · have all (k : Nat) : Closed (System.iterate C B k) := by
      induction k with
      | zero => exact closedB
      | succ k ih => exact preserve _ ih
    exact bad (e ▸ all m)
  · exact noCenterB p hc

/-! Capture-avoiding reduction preserves closedness.  For two closed
endpoints, a conversion can be represented entirely by closed terms. -/
private theorem scopeRen {x : Tm} {j k : Nat} (c : ClosedAt j x) (r : Nat → Nat)
    (h : ∀ i, i < j → r i < k) : ClosedAt k (ren r x) := by
  induction x generalizing j k r with
  | var i => exact h i c
  | app _ _ l m => exact ⟨l c.1 _ h,m c.2 _ h⟩
  | lam b ih =>
    apply ih (k := k+1) (j := j+1) c (under r)
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (h _ (Nat.lt_of_succ_lt_succ hi))

private theorem scopeSub {x : Tm} {j k : Nat} (c : ClosedAt j x) (s : Nat → Tm)
    (h : ∀ i, i < j → ClosedAt k (s i)) : ClosedAt k (subst s x) := by
  induction x generalizing j k s with
  | var i => exact h i c
  | app _ _ l m => exact ⟨l c.1 _ h,m c.2 _ h⟩
  | lam b ih =>
    apply ih (k := k+1) (j := j+1) c (up s)
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i =>
      rw [up,shift_eq]
      exact scopeRen (h _ (Nat.lt_of_succ_lt_succ hi)) _ (fun _ h => Nat.succ_lt_succ h)

private theorem scopeStep {x y : Tm} {k : Nat} (e : Step x y)
    (c : ClosedAt k x) : ClosedAt k y := by
  induction e generalizing k with
  | root b a =>
    apply scopeSub (j := k+1) (x := b) c.1 (betaSub a)
    intro i hi
    cases i with
    | zero => exact c.2
    | succ i => exact Nat.lt_of_succ_lt_succ hi
  | appLeft _ ih => exact ⟨ih c.1,c.2⟩
  | appRight _ ih => exact ⟨c.1,ih c.2⟩
  | lam _ ih => exact ih (k := k+1) c

theorem preservesClosedA (x : Tm) (c : Closed x) : Closed (Strategy.A x) := by
  rcases Strategy.oneStep x with ⟨_,p⟩ | s
  · exact p.symm ▸ c
  · exact scopeStep s c

def ClosedChange (x y : Tm) := Closed x ∧ Closed y ∧ Change x y

private theorem inside {x y : Tm} (h : Multi x y) (c : Closed x) :
    Closed y ∧ Path ClosedChange x y ∧ Path ClosedChange y x := by
  induction h with
  | refl => exact ⟨c,.nil _,.nil _⟩
  | tail _ e ih =>
    have d := scopeStep e ih.1
    exact ⟨d,ih.2.1.trans (.one ⟨ih.1,d,.inl e⟩),.cons ⟨d,ih.1,.inr e⟩ ih.2.2⟩

theorem closedPath {x y : Tm} (cx : Closed x) (cy : Closed y) (h : Converts x y) :
    Path ClosedChange x y := by
  obtain ⟨z,a,b⟩ := joined h
  exact (inside a cx).2.1.trans (inside b cy).2.2

/-! Restrict the graph used by the construction.  Keeping the same vertex type
lets us reuse the original bounds.  Only closed starts are claimed below. -/
namespace Restricted

open Joining

def closedDec (k : Nat) (x : Tm) : Decidable (ClosedAt k x) :=
  match x with
  | var i => inferInstanceAs (Decidable (i < k))
  | lam b => closedDec (k+1) b
  | app f a =>
    letI := closedDec k f
    letI := closedDec k a
    inferInstanceAs (Decidable (ClosedAt k f ∧ ClosedAt k a))

def g : Chains.Graph Tm where
  edge x y := graph.edge x y ∧ (Closed x ↔ Closed y)
  symm e := ⟨graph.symm e.1,e.2.symm⟩
  rank := rank
  inj := rank_inj

instance : DecidableRel g.edge := fun x y =>
  letI := closedDec 0 x
  letI := closedDec 0 y
  inferInstanceAs (Decidable (graph.edge x y ∧ (ClosedAt 0 x ↔ ClosedAt 0 y)))

theorem closedWrap (k : Nat) (x : Tm) : Closed (wrap k x) ↔ Closed x := by
  refine ⟨fun c => scopeStep (unwrap k x) c,fun c => ?_⟩
  have cp : Closed (pad k) := by
    induction k with
    | zero => exact Nat.zero_lt_succ _
    | succ k ih => exact weaken ih
  exact ⟨scopeRen c Nat.succ (fun i hi => Nat.succ_lt_succ hi),cp⟩

theorem freshEdge (k : Nat) (x : Tm) : g.edge (wrap k x) x :=
  ⟨.inl (unwrap k x),closedWrap _ _⟩

theorem room : g.Room where
  neighbor x k := ⟨_,g.symm (freshEdge k x),wide k x⟩
  bridge x y k p := by
    apply g.prepend (g.symm (freshEdge k x)) (wide k x)
    induction p with
    | nil => exact .last (freshEdge k _)
    | cons e _ ih =>
      have ok := (closedWrap k _).trans (e.2.trans (closedWrap k _).symm)
      exact g.prepend ⟨wrapped k e.1,ok⟩ (wide k _) ih

def enumStep := g.E syntaxCover room

theorem edge (x : Tm) : g.edge x (enumStep x) := g.edgeE syntaxCover room x

theorem enumeration :
    (∀ x, Closed x → Closed (enumStep x) ∧ Change x (enumStep x)) ∧
    (∀ x, Closed x → ∃ s, Closed s ∧ Converts x s ∧
      ∀ y, Closed y → Converts x y → Visits enumStep s y) := by
  refine ⟨fun x c => ⟨(edge x).2.mp c,(edge x).1⟩,?_⟩
  intro x cx
  obtain ⟨s,xs,cover⟩ := g.enumerates syntaxCover room x
  have cs : ∀ a b, Path g.edge a b → Closed a → Closed b := by
    intro a b h
    induction h with
    | nil => exact id
    | cons e _ ih => exact fun c => ih (e.2.mp c)
  refine ⟨s,cs _ _ xs cx,xs.map (fun _ _ e => e.1),?_⟩
  intro y cy h
  exact cover y ((closedPath cx cy h).map
    (fun _ _ e => ⟨e.2.2,fun _ => e.2.1,fun _ => e.1⟩))

open RedirectCore

theorem suffixClosed {x} (cx : Closed x) :
    ∃ b, ∀ y, Closed y → Converts x y → b < rank y → Visits enumStep x y := by
  obtain ⟨s,_,_,reach⟩ := enumeration.2 x cx
  obtain ⟨k,hk⟩ := reach x cx (.nil _)
  refine ⟨prefixBound rank enumStep s k,?_⟩
  intro y cy xy high
  obtain ⟨n,hn⟩ := reach y cy xy
  have le : k ≤ n := by
    apply Nat.le_of_not_gt
    intro lt
    have t := prefixBound_spec rank enumStep s lt
    rw [hn] at t
    exact Nat.not_lt_of_ge t high
  exact ⟨n-k,by rw [← hk, ← iterate_add, Nat.add_sub_of_le le, hn]⟩

def joinStep (x : Tm) := (redirect x).getD (enumStep x)

theorem legal (x : Tm) (cx : Closed x) : Closed (joinStep x) ∧ Change x (joinStep x) := by
  unfold joinStep
  cases e : redirect x with
  | none => exact enumeration.1 x cx
  | some d =>
    have s := (redirect_ok e).1
    exact ⟨scopeStep s cx,.inl s⟩

theorem follow {x y} (v : Visits enumStep x y) :
    Converts x y ∧ (Visits joinStep x y ∨ ∃ d, Center d ∧ Converts x d ∧ Visits joinStep x d) := by
  obtain ⟨n,rfl⟩ := v
  induction n with
  | zero => exact ⟨.nil _,.inl ⟨0,rfl⟩⟩
  | succ n ih =>
    let w := System.iterate enumStep x n
    refine ⟨ih.1.trans (.one (edge w).1),?_⟩
    rcases ih.2 with ⟨k,hk⟩ | reached
    · change System.iterate joinStep x k = w at hk
      cases e : redirect w with
      | none =>
        exact .inl ⟨k+1,by rw [System.iterate,hk]; change joinStep w = enumStep w; simp [joinStep,e]⟩
      | some d =>
        obtain ⟨s,cert⟩ := redirect_ok e
        exact .inr ⟨d,cert,ih.1.trans (.one (.inl s)),k+1,by rw [System.iterate,hk]; simp [joinStep,e]⟩
    · exact .inr reached

theorem reachesCenter {x c} (cx : Closed x) (p : Converts x c) (hc : Center c) :
    Visits joinStep x c := by
  obtain ⟨b,suf⟩ := suffixClosed cx
  obtain ⟨k,ok⟩ := (test c).full hc
  let w := wrap (max k b) c
  have cw : Closed w := (closedWrap _ _).mpr (inside (reaches hc p) cx).1
  have high : max k b < rank w := wide _ _
  have wc : Step w c := unwrap _ _
  have path := p.trans (.one (.inr wc))
  rcases (follow (suf w cw path (by omega))).2 with ⟨m,hit⟩ | ⟨d,hd,pd,q⟩
  · cases e : redirect w with
    | none =>
      exact (List.find?_eq_none.mp e c ((mem_steps_iff_step _ _).mpr wc)
        (ok (rank w) (by omega))).elim
    | some d =>
      obtain ⟨wd,hd⟩ := redirect_ok e
      have eq := Joining.unique hd hc (.cons (.inr wd) (.one (.inl wc)))
      exact ⟨m+1,by rw [System.iterate,hit]; simp [joinStep,e,eq]⟩
  · exact Joining.unique hd hc ((graph.reverse pd).trans p) ▸ q

theorem meeting :
    (∀ x, Closed x → Closed (joinStep x) ∧ Change x (joinStep x)) ∧
    (∀ x y, Closed x → Closed y → Converts x y →
        ∃ m n z, Closed z ∧ System.iterate joinStep x m = z ∧
          System.iterate joinStep y n = z ∧ Multi x z ∧ Multi y z) := by
  refine ⟨legal,?_⟩
  intro x y cx cy p
  by_cases has : ∃ c, Converts x c ∧ Center c
  · obtain ⟨c,xc,hc⟩ := has
    have yc := (graph.reverse p).trans xc
    obtain ⟨m,u⟩ := reachesCenter cx xc hc
    obtain ⟨n,v⟩ := reachesCenter cy yc hc
    exact ⟨m,n,c,(inside (reaches hc xc) cx).1,u,v,reaches hc xc,reaches hc yc⟩
  · obtain ⟨d,xd,yd⟩ := joined p
    obtain ⟨k,u⟩ := suffixClosed cx
    obtain ⟨l,v⟩ := suffixClosed cy
    obtain ⟨z,dz,high⟩ := infiniteCase xd has (max k l)
    have xz := Strategy.trans xd dz
    have yz := Strategy.trans yd dz
    have cz := (inside xz cx).1
    obtain ⟨m,h⟩ := (follow (u z cz (converted xz) (by omega))).2.resolve_right
      (fun ⟨c,hc,xc,_⟩ => has ⟨c,xc,hc⟩)
    obtain ⟨n,i⟩ := (follow (v z cz (converted yz) (by omega))).2.resolve_right
      (fun ⟨c,hc,yc,_⟩ => has ⟨c,p.trans yc,hc⟩)
    exact ⟨m,n,z,cz,h,i,xz,yz⟩

end Restricted
end FrontierResearch.ClosedVariants
