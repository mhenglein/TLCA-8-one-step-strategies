import FrontierResearch.Cofinal

/-! Finite disjoint chains with least heads. -/
namespace FrontierResearch.Chains
open Cofinal
variable {α : Type}

structure Graph (α : Type) where
  edge : α → α → Prop
  symm : ∀ {x y}, edge x y → edge y x
  rank : α → Nat
  inj : ∀ {x y}, rank x = rank y → x = y

abbrev Route (p : Table α) := Path (Fixed p)
def Source (p : Table α) (x : α) := ∀ y, ¬ Fixed p y x

variable {p q : Table α} {x y z : α}

theorem keep (h : p ⊆ q) (e : Route p x y) : Route q x y := e.map fun _ _ k => h k

namespace Graph
variable (g : Graph α)

def Link (p : Table α) (x y : α) :=
  g.edge x y ∧ (∀ v, Fixed p x v → v = y) ∧ (∀ u, Fixed p u y → u = x)

def Ends (p : Table α) (u : α) :=
  ∃ h t, Source p h ∧ g.rank h ≤ g.rank u ∧ Route p h u ∧ Route p u t ∧ Free p t

structure Good (p : Table α) : Prop where
  valid : ∀ x y, Fixed p x y → g.Link p x y
  covers : ∀ x, g.Ends p x

theorem empty : g.Good [] := by
  constructor
  · simp [Fixed]
  · intro x
    exact ⟨x,x,by simp [Source,Fixed],Nat.le_refl _,.nil _,.nil _,by simp [Free,Fixed]⟩

theorem sameTail (h : g.Good p) (a : Route p x y) (b : Route p x z)
    (fy : Free p y) (fz : Free p z) : y = z := by
  induction a with
  | nil =>
    cases b with
    | nil => rfl
    | cons e _ => exact (fy _ e).elim
  | cons e _ ih =>
    cases b with
    | nil => exact (fz _ e).elim
    | cons d t =>
      cases (h.valid _ _ e).2.1 _ d
      exact ih t fy

theorem sameHead (h : g.Good p) (a : Route p x z) (b : Route p y z)
    (sx : Source p x) (sy : Source p y) : x = y := by
  have rev {x y} (r : Route p x y) : Path (fun u v => Fixed p v u) y x := by
    induction r with
    | nil => exact .nil _
    | cons e _ ih => exact ih.trans (.one e)
  suffices ∀ t, Path (fun u v => Fixed p v u) t x → Path (fun u v => Fixed p v u) t y → x = y from
    this z (rev a) (rev b)
  clear a b
  intro t m n
  induction m with
  | nil => cases n with
    | nil => rfl
    | cons e _ => exact (sx _ e).elim
  | cons e _ ih =>
    cases n with
    | nil => exact (sy _ e).elim
    | cons d r =>
      cases (h.valid _ _ e).2.2 _ d
      exact ih sx r

theorem sources (a : Source p z) (ne : z ≠ y) : Source ((x,y)::p) z := by
  intro t e
  rcases List.mem_cons.mp e with eq | f
  · exact ne (congrArg Prod.snd eq)
  · exact a t f

theorem tails (a : Free p z) (ne : z ≠ x) : Free ((x,y)::p) z := by
  intro t e
  rcases List.mem_cons.mp e with eq | f
  · exact ne (congrArg Prod.fst eq)
  · exact a t f

theorem link {a b} (h : g.Good p) (sx : Source p x) (rx : Route p x a)
    (fa : Free p a) (sy : Source p y) (ry : Route p y b) (fb : Free p b)
    (less : g.rank x < g.rank y) (e : g.edge a y) : g.Good ((a,y)::p) := by
  have ne : x ≠ y := fun w => Nat.ne_of_lt less (congrArg g.rank w)
  have nt : b ≠ a := fun w => ne (g.sameHead h rx (w ▸ ry) sx sy)
  have incl : p ⊆ (a,y)::p := fun _ k => List.mem_cons_of_mem _ k
  have ab : Route ((a,y)::p) a y := .one List.mem_cons_self
  constructor
  · intro u v m
    rcases List.mem_cons.mp m with eq | old
    · cases Prod.mk.inj eq with
      | intro i j =>
        subst u v
        refine ⟨e,?_,?_⟩
        · intro t k
          exact (List.mem_cons.mp k).elim (fun b => congrArg Prod.snd b) (fun w => (fa _ w).elim)
        · intro t k
          exact (List.mem_cons.mp k).elim (fun b => congrArg Prod.fst b) (fun w => (sy _ w).elim)
    · obtain ⟨legal,f,i⟩ := h.valid _ _ old
      refine ⟨legal,?_,?_⟩
      · intro t k
        rcases List.mem_cons.mp k with d | k
        · have w : u = a := congrArg Prod.fst d
          exact (fa v (w ▸ old)).elim
        · exact f _ k
      · intro t k
        rcases List.mem_cons.mp k with d | k
        · have w : v = y := congrArg Prod.snd d
          exact (sy u (w ▸ old)).elim
        · exact i _ k
  · intro u
    obtain ⟨s,t,hs,le,su,ut,ft⟩ := h.covers u
    have up : ∃ l, Source ((a,y)::p) l ∧ g.rank l ≤ g.rank u ∧ Route ((a,y)::p) l u := by
      by_cases k : s = y
      · subst s
        exact ⟨x,sources sx ne,Nat.le_trans (Nat.le_of_lt less) le,
          (keep incl rx).trans (ab.trans (keep incl su))⟩
      · exact ⟨s,sources hs k,le,keep incl su⟩
    obtain ⟨l,sl,ll,lu⟩ := up
    by_cases k : t = a
    · subst t
      exact ⟨l,b,sl,ll,lu,(keep incl ut).trans (ab.trans (keep incl ry)),tails fb nt⟩
    · exact ⟨l,t,sl,ll,lu,keep incl ut,tails ft k⟩


/-- Conversion path whose interior vertices are fresh, with no repetition. -/
inductive Bridge : (α → Prop) → α → α → Prop
  | last {P a b} : g.edge a b → Bridge P a b
  | step {P a b c} : g.edge a b → P b →
      Bridge (fun v => P v ∧ v ≠ b) b c → Bridge P a c

theorem Bridge.mono {g : Graph α} {P Q : α → Prop}
    (r : g.Bridge P x y) (f : ∀ z, P z → Q z) : g.Bridge Q x y := by
  induction r generalizing Q with
  | last e => exact .last e
  | step e h _ ih => exact .step e (f _ h) (ih fun z k => ⟨f z k.1,k.2⟩)

theorem avoid {P : α → Prop} (z : α) (r : g.Bridge P x y) :
    g.Bridge (fun v => P v ∧ v ≠ z) x y ∨ g.Bridge (fun v => P v ∧ v ≠ z) z y := by
  induction r with
  | last e => exact .inl (.last e)
  | @step P a b c e h t ih =>
    by_cases k : b = z
    · subst b; exact .inr t
    rcases ih with m | m
    · exact .inl (.step e ⟨h,k⟩ (m.mono fun _ f => ⟨⟨f.1.1,f.2⟩,f.1.2⟩))
    · exact .inr (m.mono fun _ f => ⟨f.1.1,f.2⟩)

theorem prepend {P : α → Prop} (e : g.edge x y) (h : P y) (r : g.Bridge P y z) :
    g.Bridge P x z := .step e h ((g.avoid y r).elim id id)

def Spare (p : Table α) (x y v : α) :=
  Free p v ∧ Source p v ∧ g.rank x < g.rank v ∧ v ≠ y

theorem connect {a b} (h : g.Good p) (sx : Source p x) (rx : Route p x a)
    (fa : Free p a) (sy : Source p y) (ry : Route p y b) (fb : Free p b)
    (less : g.rank x < g.rank y) {P : α → Prop}
    (bridge : g.Bridge P a y) (fresh : ∀ v, P v → g.Spare p x y v) :
    ∃ q, p ⊆ q ∧ g.Good q ∧ Source q x ∧ Route q x y ∧ Free q b := by
  induction bridge generalizing p b with
  | @last P a y e =>
    have ne : x ≠ y := fun w => Nat.ne_of_lt less (congrArg g.rank w)
    have nt : b ≠ a := fun w => ne (g.sameHead h rx (w ▸ ry) sx sy)
    have incl : p ⊆ (a,y)::p := fun _ k => List.mem_cons_of_mem _ k
    exact ⟨_,incl,g.link h sx rx fa sy ry fb less e,sources sx ne,
      (keep incl rx).trans (.one List.mem_cons_self),tails fb nt⟩
  | @step P a v y e hv _ ih =>
    obtain ⟨fv,sv,lv,nv⟩ := fresh _ hv
    have ne : x ≠ v := fun w => Nat.ne_of_lt lv (congrArg g.rank w)
    have nt : b ≠ a := fun w => Nat.ne_of_lt less
      (congrArg g.rank (g.sameHead h rx (w ▸ ry) sx sy))
    have va : v ≠ a := fun w => ne (g.sameHead h rx (w ▸ (Path.nil v)) sx sv)
    have incl : p ⊆ (a,v)::p := fun _ k => List.mem_cons_of_mem _ k
    have nh := g.link h sx rx fa sv (.nil _) fv lv e
    have more : ∀ z, P z ∧ z ≠ v → g.Spare ((a,v)::p) x y z := by
      rintro z ⟨hz,k⟩
      obtain ⟨fz,sz,lz,nz⟩ := fresh _ hz
      have za : z ≠ a := fun w => Nat.ne_of_lt lz
        (congrArg g.rank (g.sameHead h rx (w ▸ (Path.nil z)) sx sz))
      exact ⟨tails fz za,sources sz k,lz,nz⟩
    obtain ⟨q,pq,k,m,r,s⟩ := ih nh (sources sx ne)
      ((keep incl rx).trans (.one List.mem_cons_self)) (tails fv va)
      (sources sy (Ne.symm nv)) (keep incl ry) (tails fb nt) less more
    exact ⟨q,incl.trans pq,k,m,r,s⟩



theorem reverse (r : Path g.edge x y) : Path g.edge y x := by
  induction r with
  | nil => exact .nil _
  | cons e _ ih => exact ih.trans (.one (g.symm e))

theorem along (h : g.Good p) (r : Route p x y) : Path g.edge x y :=
  r.map fun _ _ e => (h.valid _ _ e).1

/-- Arbitrarily large neighbors, and fresh bridges between connected endpoints. -/
structure Room : Prop where
  neighbor : ∀ x k, ∃ v, g.edge x v ∧ k < g.rank v
  bridge : ∀ x y k, Path g.edge x y → g.Bridge (fun v => k < g.rank v) x y

def limit : Table α → Nat
  | [] => 0
  | (a,b)::p => max (g.rank a) (max (g.rank b) (limit p))

theorem within (e : Fixed p x y) : g.rank x ≤ g.limit p ∧ g.rank y ≤ g.limit p := by
  induction p with
  | nil => cases e
  | cons z p ih =>
    rcases z with ⟨a,b⟩
    rw [limit]
    rcases List.mem_cons.mp e with he | he
    · cases he; omega
    · have := ih he; omega

theorem unused (e : g.limit p < g.rank x) : Free p x ∧ Source p x :=
  ⟨fun _ m => Nat.not_lt_of_ge (g.within m).1 e,fun _ m => Nat.not_lt_of_ge (g.within m).2 e⟩

def Merged (p : Table α) (u v : α) :=
  ∃ s t, Source p s ∧ g.rank s ≤ g.rank u ∧ g.rank s ≤ g.rank v ∧
    Route p s u ∧ Route p s v ∧ Route p u t ∧ Route p v t ∧ Free p t

theorem mergeOrdered {s a t b} (room : g.Room) (h : g.Good p) (c : Path g.edge x y)
    (ss : Source p s) (lx : g.rank s ≤ g.rank x) (sx : Route p s x)
    (xa : Route p x a) (fa : Free p a)
    (st : Source p t) (ly : g.rank t ≤ g.rank y) (ty : Route p t y)
    (yb : Route p y b) (fb : Free p b) (le : g.rank s ≤ g.rank t) :
    ∃ q, p ⊆ q ∧ g.Good q ∧ g.Merged q x y := by
  rcases Nat.eq_or_lt_of_le le with eq | lt
  · have e := g.inj eq
    subst t
    have ta : a = b := g.sameTail h (sx.trans xa) (ty.trans yb) fa fb
    subst b
    exact ⟨p,List.Subset.refl _,h,s,a,ss,lx,ly,sx,ty,xa,yb,fa⟩
  · have con := (g.reverse (g.along h xa)).trans (c.trans (g.reverse (g.along h ty)))
    have br := room.bridge a t (max (g.limit p) (g.rank t)) con
    have fresh : ∀ v, max (g.limit p) (g.rank t) < g.rank v → g.Spare p s t v := by
      intro v large
      have u := g.unused (p := p) (x := v) (by omega)
      exact ⟨u.1,u.2,by omega,fun e => by subst v; omega⟩
    obtain ⟨q,incl,good,hs,r,f⟩ := g.connect h ss (sx.trans xa) fa st (ty.trans yb) fb lt br fresh
    have toB : Route q x b := by
      have follow : ∀ w, Route q s w → Route q s b → Route q w b := by
        intro w m n
        obtain ⟨_,t',_,_,_,wt,ft⟩ := good.covers w
        have te := g.sameTail good (m.trans wt) n ft f
        exact te ▸ wt
      exact follow x (keep incl sx) (r.trans (keep incl (ty.trans yb)))
    exact ⟨q,incl,good,s,b,hs,lx,Nat.le_trans le ly,keep incl sx,
      r.trans (keep incl ty),toB,keep incl yb,f⟩

theorem merge (room : g.Room) (h : g.Good p) (c : Path g.edge x y) :
    ∃ q, p ⊆ q ∧ g.Good q ∧ g.Merged q x y := by
  obtain ⟨s,a,ss,lx,sx,xa,fa⟩ := h.covers x
  obtain ⟨t,b,st,ly,ty,yb,fb⟩ := h.covers y
  rcases Nat.le_total (g.rank s) (g.rank t) with le | le
  · exact g.mergeOrdered room h c ss lx sx xa fa st ly ty yb fb le
  · obtain ⟨q,incl,k,u,v,w,l,m,r,d,e,f,j⟩ :=
      g.mergeOrdered room h (g.reverse c) st ly ty yb fb ss lx sx xa fa le
    exact ⟨q,incl,k,u,v,w,m,l,d,r,f,e,j⟩

def Served (p : Table α) (x y : α) :=
  (∃ u, Fixed p x u) ∧ (∃ v, Fixed p y v) ∧
    ∃ s, g.rank s ≤ g.rank x ∧ g.rank s ≤ g.rank y ∧ Route p s x ∧ Route p s y

theorem extend (room : g.Room) (h : g.Good p) (c : Path g.edge x y) :
    ∃ q, p ⊆ q ∧ g.Good q ∧ g.Served q x y := by
  obtain ⟨q,pq,k,s,t,src,lx,ly,sx,sy,xt,yt,ft⟩ := g.merge room h c
  obtain ⟨v,e,lv⟩ := room.neighbor t (max (g.rank s) (g.limit q))
  obtain ⟨fv,sv⟩ := g.unused (x := v) (p := q) (by omega)
  have ok := g.link k src (sx.trans xt) ft sv (.nil _) fv (by omega) e
  have inc : q ⊆ (t,v)::q := fun _ k => List.mem_cons_of_mem _ k
  have assigned : ∀ z, Route q z t → ∃ w, Fixed ((t,v)::q) z w := by
    intro z r
    cases r with
    | nil => exact ⟨_,List.mem_cons_self⟩
    | cons m _ => exact ⟨_,inc m⟩
  exact ⟨_,pq.trans inc,ok,assigned x xt,assigned y yt,s,lx,ly,keep inc sx,keep inc sy⟩


variable [DecidableEq α] [DecidableRel g.edge]

instance (p : Table α) (x : α) : Decidable (Free p x) := by
  apply decidable_of_iff (∀ e ∈ p, e.1 ≠ x)
  exact ⟨fun h y hy => h (x,y) hy rfl,by rintro h ⟨a,b⟩ m (rfl : a = x); exact h b m⟩

instance (p : Table α) (x : α) : Decidable (Source p x) := by
  apply decidable_of_iff (∀ e ∈ p, e.2 ≠ x)
  exact ⟨fun h y hy => h (y,x) hy rfl,by rintro h ⟨a,b⟩ m (rfl : b = x); exact h a m⟩

instance (p : Table α) (a b : α) : Decidable (g.Link p a b) := by
  apply decidable_of_iff (g.edge a b ∧ (∀ e ∈ p, e.1 = a → e.2 = b) ∧
    (∀ e ∈ p, e.2 = b → e.1 = a))
  constructor
  · exact fun ⟨e,h,k⟩ => ⟨e,fun v w => h (a,v) w rfl,fun u w => k (u,b) w rfl⟩
  · rintro ⟨e,h,k⟩
    refine ⟨e,?_,?_⟩
    · rintro ⟨u,v⟩ m (rfl : u = a); exact h v m
    · rintro ⟨u,v⟩ m (rfl : v = b); exact k u m

def endsTest (a : Cover α) (p : Table α) (u : α) : Probe (g.Ends p u) :=
  Probe.someOf (p := fun h => ∃ t, Source p h ∧ g.rank h ≤ g.rank u ∧
    Route p h u ∧ Route p u t ∧ Free p t) a fun h =>
    Probe.someOf (p := fun t => Source p h ∧ g.rank h ≤ g.rank u ∧
      Route p h u ∧ Route p u t ∧ Free p t) a fun t =>
      (Probe.check (Source p h)).both ((Probe.check (g.rank h ≤ g.rank u)).both
        ((paths a (Fixed p) h u).both ((paths a (Fixed p) u t).both (.check (Free p t)))))

def goodTest (a : Cover α) (p : Table α) : Probe (g.Good p) := by
  have test := Probe.every (p := fun e => g.Ends p e.1 ∧ g.Ends p e.2) p
    fun e => (g.endsTest a p e.1).both (g.endsTest a p e.2)
  refine ((Probe.check (∀ e ∈ p, g.Link p e.1 e.2)).both test).iff ⟨?_,?_⟩
  · rintro ⟨k,m⟩
    refine ⟨fun u v e => k (u,v) e,?_⟩
    intro x
    by_cases i : ∃ y, Fixed p x y
    · obtain ⟨y,e⟩ := i; exact (m (x,y) e).1
    by_cases j : ∃ y, Fixed p y x
    · obtain ⟨y,e⟩ := j; exact (m (y,x) e).2
    exact ⟨x,x,fun v h => j ⟨v,h⟩,Nat.le_refl _,.nil _,.nil _,fun v h => i ⟨v,h⟩⟩
  · exact fun h => ⟨fun e m => h.valid _ _ m,fun _ _ => ⟨h.covers _,h.covers _⟩⟩

def servedTest (a : Cover α) (p : Table α) (x y : α) : Probe (g.Served p x y) :=
  (Probe.someOf (p := Fixed p x) a fun u => .check (Fixed p x u)).both
    ((Probe.someOf (p := Fixed p y) a fun v => .check (Fixed p y v)).both
      (Probe.someOf (p := fun s => g.rank s ≤ g.rank x ∧ g.rank s ≤ g.rank y ∧
        Route p s x ∧ Route p s y) a fun s =>
          (Probe.check (g.rank s ≤ g.rank x)).both ((Probe.check (g.rank s ≤ g.rank y)).both
            ((paths a (Fixed p) s x).both (paths a (Fixed p) s y)))))

def advance (a : Cover α) (room : g.Room) (p : Table α) (h : g.Good p)
    (x y : α) (c : Path g.edge x y) : {q // p ⊆ q ∧ g.Good q ∧ g.Served q x y} :=
  Probe.seek (a.prod a).lists (fun q => (Probe.check (p ⊆ q)).both
    ((g.goodTest a q).both (g.servedTest a q x y))) (g.extend room h c)


omit [DecidableEq α] [DecidableRel g.edge] in
theorem persists (e : g.Served p x y) (pq : p ⊆ q) : g.Served q x y := by
  obtain ⟨⟨u,a⟩,⟨v,b⟩,s,k,l,m,n⟩ := e
  exact ⟨⟨u,pq a⟩,⟨v,pq b⟩,s,k,l,keep pq m,keep pq n⟩

abbrev State := {p : Table α // g.Good p}

variable (a : Cover α) (room : g.Room)
def check (n : Nat) (e : α × α) := (paths a g.edge e.1 e.2).test n

def handle (room : g.Room) (n : Nat) (s : g.State) (e : α × α) :
    {t : g.State // s.val ⊆ t.val ∧ (g.check a n e → g.Served t.val e.1 e.2)} :=
  if h : g.check a n e then
    let q := g.advance a room s.val s.property e.1 e.2 ((paths a g.edge e.1 e.2).sound n h)
    ⟨⟨q.val,q.property.2.1⟩,q.property.1,fun _ => q.property.2.2⟩
  else ⟨s,List.Subset.refl _,fun k => (h k).elim⟩

def batch (room : g.Room) (n : Nat) (s : g.State) : (xs : List (α × α)) →
    {t : g.State // s.val ⊆ t.val ∧ ∀ e ∈ xs, g.check a n e → g.Served t.val e.1 e.2}
  | [] => ⟨s,List.Subset.refl _,by simp⟩
  | e :: es =>
    let t := batch room n s es
    let u := g.handle a room n t.val e
    ⟨u.val,t.property.1.trans u.property.1,by
      intro j m h
      rcases List.mem_cons.mp m with rfl | k
      · exact u.property.2 h
      · exact g.persists (t.property.2 j k h) u.property.1⟩

def stages (room : g.Room) : Nat → g.State
  | 0 => ⟨[],g.empty⟩
  | n+1 => (g.batch a room n (stages room n) ((a.prod a).atDepth n)).val

theorem grows {n m : Nat} (le : n ≤ m) (room : g.Room) :
    (g.stages a room n).val ⊆ (g.stages a room m).val := by
  induction le with
  | refl => exact List.Subset.refl _
  | @step m _ ih =>
    exact ih.trans (g.batch a room m (g.stages a room m) ((a.prod a).atDepth m)).property.1

theorem covered (room : g.Room) (c : Path g.edge x y) :
    ∃ n, g.Served (g.stages a room n).val x y := by
  obtain ⟨k,h⟩ := (a.prod a).full (x,y)
  obtain ⟨l,t⟩ := (paths a g.edge x y).full c
  let n := max k l
  exact ⟨n+1,(g.batch a room n (g.stages a room n) ((a.prod a).atDepth n)).property.2
    (x,y) (h n (Nat.le_max_left _ _)) (t n (Nat.le_max_right _ _))⟩

/-- The empty walk witnesses the self-request even at depth zero. -/
theorem selfCheck (n : Nat) (x : α) : g.check a n (x,x) := by
  have h : [] ∈ a.words n := by cases n <;> simp [Cover.words]
  unfold check paths
  apply List.any_eq_true.mpr
  exact ⟨[],h,@decide_eq_true _ (walkDec g.edge x x []) rfl⟩

theorem assigned (room : g.Room) (x : α) :
    ∃ y, Fixed (g.stages a room ((System.index a x).val+1)).val x y := by
  let k := (System.index a x).val
  have h : x ∈ a.atDepth k := (System.index a x).property
  have m : (x,x) ∈ (a.prod a).atDepth k :=
    List.mem_flatMap.mpr ⟨x,h,List.mem_map.mpr ⟨x,h,rfl⟩⟩
  exact ((g.batch a room k (g.stages a room k) ((a.prod a).atDepth k)).property.2
    (x,x) m (g.selfCheck a k x)).1

/-- The default is unreachable by assigned. -/
def E (room : g.Room) (x : α) :=
  (((g.stages a room ((System.index a x).val+1)).val.find?
    (fun e => decide (e.1 = x))).getD (x,x)).2

theorem entry (room : g.Room) (x : α) :
    Fixed (g.stages a room ((System.index a x).val+1)).val x (g.E a room x) := by
  obtain ⟨v,h⟩ := g.assigned a room x
  unfold E
  generalize he : List.find? _ _ = z
  cases z with
  | none => exact (List.find?_eq_none.mp he (x,v) h (decide_eq_true rfl)).elim
  | some e =>
    have eq : e.1 = x := of_decide_eq_true
      (List.find?_some (p := fun u : α × α => decide (u.1 = x)) he)
    have m := List.mem_of_find?_eq_some he
    change Fixed _ x e.2
    unfold Fixed
    exact (congrArg (fun s => (s,e.2)) eq) ▸ m

theorem edgeE (room : g.Room) (x : α) : g.edge x (g.E a room x) :=
  ((g.stages a room _).property.valid _ _ (g.entry a room x)).1

theorem follows (room : g.Room) {n} (e : Fixed (g.stages a room n).val x y) :
    g.E a room x = y := by
  let m := (System.index a x).val+1
  have k := (g.stages a room (max n m)).property.valid x y
    (g.grows a (Nat.le_max_left n m) room e)
  exact k.2.1 _ (g.grows a (Nat.le_max_right n m) room (g.entry a room x))

theorem orbit (room : g.Room) {n} (r : Route (g.stages a room n).val x y) :
    ∃ i, System.iterate (g.E a room) x i = y := by
  apply r.snocInd (motive := fun t => ∃ i, System.iterate (g.E a room) x i = t) ⟨0,rfl⟩
  rintro u v _ ⟨i,rfl⟩ e
  exact ⟨i+1,g.follows a room e⟩

omit [DecidableEq α] [DecidableRel g.edge] in
theorem least (P : α → Prop) (h : P x) : ∃ s, P s ∧ ∀ t, P t → g.rank s ≤ g.rank t := by
  suffices ∀ n, ∀ u, P u → g.rank u = n → ∃ s, P s ∧ ∀ t, P t → g.rank s ≤ g.rank t from
    this _ x h rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hu e
    by_cases smaller : ∃ t, P t ∧ g.rank t < n
    · obtain ⟨t,p,l⟩ := smaller
      exact ih _ l t p rfl
    exact ⟨u,hu,fun t pt => Nat.le_of_not_lt fun k => smaller ⟨t,pt,e ▸ k⟩⟩

theorem enumerates (room : g.Room) (x : α) :
    ∃ s, Path g.edge x s ∧ ∀ y, Path g.edge x y → ∃ n, System.iterate (g.E a room) s n = y := by
  obtain ⟨s,xs,least⟩ := g.least (Path g.edge x) (.nil x)
  refine ⟨s,xs,?_⟩
  intro y xy
  obtain ⟨n,_,_,u,le,_,us,uy⟩ := g.covered a room ((g.reverse xs).trans xy)
  have xu := xs.trans (g.reverse (g.along (g.stages a room n).property us))
  have eq := g.inj (Nat.le_antisymm le (least u xu))
  subst u
  exact g.orbit a room uy

end Graph
end FrontierResearch.Chains
