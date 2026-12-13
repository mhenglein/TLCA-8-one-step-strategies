/-!
Finite commitments for one-step cofinal reduction.
The graph hypothesis is the strip consequence of parallel reduction.
-/
namespace FrontierResearch.Cofinal

variable {α : Type}

inductive Path (r : α → α → Prop) : α → α → Prop
  | nil (x) : Path r x x
  | cons {x y z} : r x y → Path r y z → Path r x z

namespace Path
variable {r s : α → α → Prop} {x y z : α}

theorem one (h : r x y) : Path r x y := .cons h (.nil _)

theorem trans (a : Path r x y) (b : Path r y z) : Path r x z := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h (ih b)

theorem map (a : Path r x y) (f : ∀ u v, r u v → s u v) : Path s x y := by
  induction a with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (f _ _ h) ih

theorem snocInd {motive : α → Prop} (p : Path r x y) (h : motive x)
    (step : ∀ a b, Path r x a → motive a → r a b → motive b) : motive y := by
  induction p with
  | nil => exact h
  | cons e _ ih =>
    exact ih (step _ _ (.nil _) h e) fun _ _ ha ma ab => step _ _ (.cons e ha) ma ab

end Path

structure System (α : Type) where
  next : α → List α
  dev : α → α
  develops : ∀ x, Path (fun u v => v ∈ next u) x (dev x)
  project : ∀ x y w, (y ∈ next x ∨ y = dev x) →
    Path (fun u v => v ∈ next u) x w → Path (fun u v => v ∈ next u) y (dev w)

abbrev Table (α : Type) := List (α × α)
def Fixed (p : Table α) (x y : α) := (x,y) ∈ p
def Free (p : Table α) (x : α) := ∀ y, ¬ Fixed p x y

namespace System
variable (g : System α)
def Edge (x y : α) := y ∈ g.next x
abbrev Red := Path g.Edge

def Allows (p : Table α) (x y : α) :=
  g.Edge x y ∧ ∀ z, Fixed p x z → z = y

def Valid (p : Table α) := ∀ x y, Fixed p x y → g.Allows p x y
def Meets (r : α → α → Prop) (x y : α) := ∃ z, Path r x z ∧ g.Red y z
def Safe (p : Table α) := ∀ x y, Fixed p x y → g.Meets (g.Allows p) x (g.dev x)

theorem reachDev {p : Table α} (hs : g.Safe p) (u : α) :
    g.Meets (g.Allows p) u (g.dev u) := by
  suffices ∀ v, g.Red u v → g.Red v (g.dev u) → g.Meets (g.Allows p) v (g.dev u) from
    this u (.nil _) (g.develops u)
  intro v h k
  generalize he : g.dev u = w at k ⊢
  induction k with
  | nil => exact ⟨_, .nil _, .nil _⟩
  | @cons a b c ab _ ih =>
    by_cases f : ∃ y, Fixed p a y
    · obtain ⟨y, ay⟩ := f
      obtain ⟨z,hz,dz⟩ := hs a y ay
      exact ⟨z, hz, Path.trans (g.project u c a (.inr he.symm) h) dz⟩
    · obtain ⟨z,hz,dz⟩ := ih (h.trans (.one ab)) he
      exact ⟨z, .cons ⟨ab, fun y ay => (f ⟨y,ay⟩).elim⟩ hz, dz⟩

theorem relative {r : α → α → Prop}
    (h : ∀ x, g.Meets r x (g.dev x))
    {x y} (p : g.Red x y) : g.Meets r x y := by
  apply p.snocInd (motive := fun t => g.Meets r x t) ⟨x,.nil _,.nil _⟩
  intro a b _ ih ab
  obtain ⟨w,xw,aw⟩ := ih
  obtain ⟨z,wz,dz⟩ := h w
  exact ⟨z,xw.trans wz,Path.trans (g.project a b w (.inl ab) aw) dz⟩

theorem join {u x y} (hx : g.Red u x) (hy : g.Red u y) : g.Meets g.Edge x y := by
  induction hx generalizing y with
  | nil => exact ⟨_,hy,.nil _⟩
  | @cons a b c ab _ ih =>
    obtain ⟨z,cz,dz⟩ := ih (y := g.dev y) (g.project a b y (.inl ab) hy)
    exact ⟨z,cz,Path.trans (g.develops y) dz⟩

/-- A demand is forever satisfied if its path uses only fixed edges. -/
def Done (p : Table α) (x : α) :=
  (g.next x = [] ∨ ∃ y, Fixed p x y) ∧ g.Meets (Fixed p) x (g.dev x)

variable {p q : Table α}

theorem add {x y} (hp : g.Valid p) (hf : Free p x) (h : g.Edge x y) :
    g.Valid ((x,y) :: p) := by
  intro u v e
  simp only [Fixed, List.mem_cons, Prod.mk.injEq] at e
  rcases e with ⟨rfl,rfl⟩ | e
  · refine ⟨h, fun z hz => ?_⟩
    simp only [Fixed, List.mem_cons, Prod.mk.injEq] at hz
    exact hz.elim And.right (fun k => (hf _ k).elim)
  · refine ⟨(hp _ _ e).1, fun z hz => ?_⟩
    simp only [Fixed, List.mem_cons, Prod.mk.injEq] at hz
    rcases hz with ⟨rfl,rfl⟩ | hz
    · exact (hf _ e).elim
    · exact (hp _ _ e).2 _ hz

def Fresh (p q : Table α) (x : α) := ∃ y, Fixed q x y ∧ ¬ Fixed p x y

/-- Install a route backwards. Stop at a first hit. When a vertex repeats,
reuse the already installed suffix instead of creating a cycle. -/
theorem install {a t z : α} (hp : g.Valid p) (path : Path (g.Allows p) a z)
    (hit : g.Red t z) :
    ∃ q, p ⊆ q ∧ g.Valid q ∧ g.Meets (Fixed q) a t ∧
      ∀ v, Fresh p q v → ¬ g.Red t v ∧ g.Meets (Fixed q) v t := by
  induction path with
  | nil =>
    exact ⟨p, List.Subset.refl _, hp, ⟨_,.nil _,hit⟩, fun _ ⟨_,h,k⟩ => (k h).elim⟩
  | @cons x y z e _ ih =>
    by_cases hx : g.Red t x
    · exact ⟨p, List.Subset.refl _, hp, ⟨_,.nil _,hx⟩, fun _ ⟨_,h,k⟩ => (k h).elim⟩
    obtain ⟨q,pq,hq,⟨w,yw,tw⟩,fresh⟩ := ih hit
    by_cases old : Fresh p q x
    · exact ⟨q,pq,hq,(fresh x old).2,fresh⟩
    by_cases has : ∃ u, Fixed p x u
    · obtain ⟨u,hu⟩ := has
      have xy : Fixed q x y := e.2 u hu ▸ (show Fixed q x u from pq hu)
      exact ⟨q,pq,hq,⟨w,.cons xy yw,tw⟩,fresh⟩
    have free : Free q x := fun u h => old ⟨u,h,fun k => has ⟨u,k⟩⟩
    have incl : ∀ u v, Fixed q u v → Fixed ((x,y)::q) u v :=
      fun _ _ h => List.mem_cons_of_mem _ h
    have route : g.Meets (Fixed ((x,y)::q)) x t :=
      ⟨w,.cons List.mem_cons_self (yw.map incl),tw⟩
    refine ⟨_, fun _ h => List.mem_cons_of_mem _ (pq h), g.add hq free e.1, route, ?_⟩
    rintro u ⟨v,uv,k⟩
    simp only [Fixed, List.mem_cons, Prod.mk.injEq] at uv
    rcases uv with ⟨rfl,rfl⟩ | uv
    · exact ⟨hx,route⟩
    · obtain ⟨h, w,s,d⟩ := fresh u ⟨v,uv,k⟩
      exact ⟨h,w,s.map incl,d⟩

theorem preserve {t} (hp : g.Safe p) (hq : g.Valid q)
    (fresh : ∀ v, Fresh p q v → ¬ g.Red t v ∧ g.Meets (Fixed q) v t) : g.Safe q := by
  have lift : ∀ a b, ¬ Fresh p q a → g.Allows p a b → g.Allows q a b := by
    intro a b no e
    refine ⟨e.1, fun z hz => e.2 z ?_⟩
    exact Classical.byContradiction fun h => no ⟨z,hz,h⟩
  have afterHit : ∀ a b, Path (g.Allows p) a b → g.Red t a → Path (g.Allows q) a b := by
    intro a b r
    induction r with
    | nil => exact fun _ => .nil _
    | cons e _ ih =>
      intro h
      exact .cons (lift _ _ (fun k => (fresh _ k).1 h) e) (ih (h.trans (.one e.1)))
  intro u _ _
  obtain ⟨z,r,d⟩ := g.reachDev hp u
  suffices ∀ v, Path (g.Allows p) v z → g.Red u v → g.Meets (g.Allows q) v (g.dev u) from
    this u r (.nil _)
  intro v walk
  induction walk with
  | nil => exact fun _ => ⟨_,.nil _,d⟩
  | @cons a b c e _ ih =>
    intro ua
    by_cases f : Fresh p q a
    · obtain ⟨w,aw,tw⟩ := (fresh a f).2
      have uw := ua.trans (aw.map fun _ _ h => (hq _ _ h).1)
      obtain ⟨j,wj,dj⟩ := g.join uw (g.develops u)
      obtain ⟨l,wl,jl⟩ := g.relative (g.reachDev hp) wj
      exact ⟨l,(aw.map hq).trans (afterHit _ _ wl tw),dj.trans jl⟩
    · obtain ⟨l,bl,dl⟩ := ih r d (ua.trans (.one e.1))
      exact ⟨l,.cons (lift _ _ f e) bl,dl⟩

theorem emptyCase {x y} (hp : g.Safe p) (dx : g.Red (g.dev x) x) : g.Safe ((x,y)::p) := by
  intro u _ _
  obtain ⟨z,r,d⟩ := g.reachDev hp u
  suffices ∀ v, Path (g.Allows p) v z → g.Red u v →
      g.Meets (g.Allows ((x,y)::p)) v (g.dev u) from this u r (.nil _)
  intro v walk
  induction walk with
  | nil => exact fun _ => ⟨_,.nil _,d⟩
  | @cons a b c e _ ih =>
    intro ua
    by_cases h : a = x
    · subst a
      exact ⟨_,.nil _,Path.trans (g.project u _ x (.inr rfl) ua) dx⟩
    · obtain ⟨l,bl,dl⟩ := ih r d (ua.trans (.one e.1))
      refine ⟨l,.cons ⟨e.1,?_⟩ bl,dl⟩
      intro k hk
      simp only [Fixed, List.mem_cons, Prod.mk.injEq] at hk
      exact hk.elim (fun v => (h v.1).elim) (e.2 k)

theorem extend (hp : g.Valid p) (hs : g.Safe p) (x : α) :
    ∃ q, p ⊆ q ∧ g.Valid q ∧ g.Safe q ∧ g.Done q x := by
  obtain ⟨z,r,d⟩ := g.reachDev hs x
  by_cases h : g.Red (g.dev x) x
  · by_cases k : ∃ y, Fixed p x y
    · exact ⟨p,List.Subset.refl _,hp,hs,.inr k,x,.nil _,h⟩
    cases e : g.next x with
    | nil => exact ⟨p,List.Subset.refl _,hp,hs,.inl e,x,.nil _,h⟩
    | cons y ys =>
      have xy : g.Edge x y := by simp [Edge,e]
      exact ⟨_,fun _ h => List.mem_cons_of_mem _ h,g.add hp (fun _ a => k ⟨_,a⟩) xy,
        g.emptyCase hs h,.inr ⟨y,List.mem_cons_self⟩,x,.nil _,h⟩
  obtain ⟨q,pq,hq,m,f⟩ := g.install hp r d
  refine ⟨q,pq,hq,g.preserve hs hq f,?_,m⟩
  obtain ⟨_,a,b⟩ := m
  cases a with
  | nil => exact (h b).elim
  | cons e _ => exact .inr ⟨_,e⟩



end System

/-- A sequence of finite sets eventually containing each object. -/
structure Cover (α : Type) where
  atDepth : Nat → List α
  full : ∀ x, ∃ k, ∀ n, k ≤ n → x ∈ atDepth n

namespace Cover

def prod {β : Type} (a : Cover α) (b : Cover β) : Cover (α × β) where
  atDepth n := (a.atDepth n).flatMap fun x => (b.atDepth n).map fun y => (x,y)
  full := by
    rintro ⟨x,y⟩
    obtain ⟨k,h⟩ := a.full x
    obtain ⟨l,g⟩ := b.full y
    exact ⟨max k l,fun n e => List.mem_flatMap.mpr ⟨_,h n (by omega),
      List.mem_map.mpr ⟨_,g n (by omega),rfl⟩⟩⟩

def words (a : Cover α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => [] :: (a.atDepth n).flatMap fun x => (a.words n).map (x :: ·)

def lists (a : Cover α) : Cover (List α) where
  atDepth := a.words
  full := by
    intro xs
    induction xs with
    | nil => exact ⟨0,fun n _ => by cases n <;> simp [words]⟩
    | cons x xs ih =>
      obtain ⟨k,h⟩ := a.full x
      obtain ⟨l,t⟩ := ih
      refine ⟨max k l + 1, fun n e => ?_⟩
      cases n with
      | zero => omega
      | succ n =>
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,h n (by omega),
          List.mem_map.mpr ⟨_,t n (by omega),rfl⟩⟩)
end Cover

/-- Sound bounded tests with eventual acceptance of every true instance. -/
structure Probe (p : Prop) where
  test : Nat → Bool
  sound : ∀ n, test n → p
  full : p → ∃ k, ∀ n, k ≤ n → test n

namespace Probe
variable {P Q : Prop}

def check (p : Prop) [Decidable p] : Probe p :=
  ⟨fun _ => decide p, fun _ => of_decide_eq_true, fun h => ⟨0,fun _ _ => decide_eq_true h⟩⟩

def iff (a : Probe P) (e : P ↔ Q) : Probe Q :=
  ⟨a.test,fun n h => e.mp (a.sound n h),fun h => a.full (e.mpr h)⟩

def both (a : Probe P) (b : Probe Q) : Probe (P ∧ Q) where
  test n := a.test n && b.test n
  sound n h := ⟨a.sound n (Bool.and_eq_true_iff.mp h).1,b.sound n (Bool.and_eq_true_iff.mp h).2⟩
  full h := by
    obtain ⟨k,hk⟩ := a.full h.1
    obtain ⟨l,hl⟩ := b.full h.2
    exact ⟨max k l,fun n e => Bool.and_eq_true_iff.mpr ⟨hk n (by omega),hl n (by omega)⟩⟩

def every {p : α → Prop} (xs : List α) (f : ∀ x, Probe (p x)) :
    Probe (∀ x ∈ xs, p x) where
  test n := xs.all fun x => (f x).test n
  sound n h := fun x hx => (f x).sound n (List.all_eq_true.mp h x hx)
  full h := by
    induction xs with
    | nil => exact ⟨0,fun _ _ => rfl⟩
    | cons x xs ih =>
      obtain ⟨k,hk⟩ := (f x).full (h x List.mem_cons_self)
      obtain ⟨l,hl⟩ := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
      exact ⟨max k l,fun n e => Bool.and_eq_true_iff.mpr ⟨hk n (by omega),hl n (by omega)⟩⟩

def someOf {p : α → Prop} (a : Cover α) (f : ∀ x, Probe (p x)) :
    Probe (∃ x, p x) where
  test n := (a.atDepth n).any fun x => (f x).test n
  sound n h := by
    obtain ⟨x,_,e⟩ := List.any_eq_true.mp h
    exact ⟨x,(f x).sound n e⟩
  full h := by
    obtain ⟨x,hx⟩ := h
    obtain ⟨k,hk⟩ := (f x).full hx
    obtain ⟨l,hl⟩ := a.full x
    exact ⟨max k l,fun n e => List.any_eq_true.mpr ⟨x,hl n (by omega),hk n (by omega)⟩⟩

/-- The upper bound occurs only in the termination proof. Computation
starts at zero and stops on the first successful finite test. -/
def seek {p : α → Prop} (a : Cover α) (f : ∀ x, Probe (p x)) (h : ∃ x, p x)
    (n : Nat := 0) : {x // p x} :=
  match e : (a.atDepth n).find? (fun x => (f x).test n) with
  | some x => ⟨x,(f x).sound n (List.find?_some (p := fun y => (f y).test n) e)⟩
  | none => seek a f h (n+1)
termination_by Classical.choose ((someOf a f).full h) - n
decreasing_by
  have u := (someOf a f).full h
  have b : n < Classical.choose u := by
    apply Nat.lt_of_not_ge
    intro k
    obtain ⟨x,hx,px⟩ := List.any_eq_true.mp (Classical.choose_spec u n k)
    exact List.find?_eq_none.mp e x hx px
  exact Nat.sub_succ_lt_self _ _ b
end Probe


variable [DecidableEq α]

def Walk (r : α → α → Prop) (z : α) : α → List α → Prop
  | x, [] => x = z
  | x, y :: ys => r x y ∧ Walk r z y ys

def walkDec (r : α → α → Prop) [DecidableRel r] (z x : α) (l : List α) :
    Decidable (Walk r z x l) := by
  match l with
  | [] => exact inferInstanceAs (Decidable (x = z))
  | y :: ys =>
    letI := walkDec r z y ys
    exact inferInstanceAs (Decidable (r x y ∧ Walk r z y ys))
def paths (a : Cover α) (r : α → α → Prop) [DecidableRel r] (x y : α) :
    Probe (Path r x y) := by
  letI (l : List α) := walkDec r y x l
  refine (Probe.someOf (p := Walk r y x) a.lists (fun l => .check _)).iff ⟨?_,?_⟩
  · rintro ⟨l,h⟩
    induction l generalizing x with
    | nil => exact (show x = y from h) ▸ Path.nil _
    | cons u l ih =>
      exact .cons (show r x u ∧ Walk r y u l from h).1
        (ih u (show r x u ∧ Walk r y u l from h).2)
  · intro h
    induction h with
    | nil => exact ⟨[],rfl⟩
    | @cons u v w e _ ih =>
      obtain ⟨l,h⟩ := ih
      exact ⟨v::l,e,h⟩

namespace System
variable (g : System α)

instance (p : Table α) : DecidableRel (Fixed p) :=
  fun x y => inferInstanceAs (Decidable ((x,y) ∈ p))
instance : DecidableRel g.Edge := fun x y => inferInstanceAs (Decidable (y ∈ g.next x))
instance (p : Table α) : DecidableRel (g.Allows p) := by
  intro x y
  apply decidable_of_iff (g.Edge x y ∧ ∀ e ∈ p, e.1 = x → e.2 = y)
  constructor
  · exact fun h => ⟨h.1,fun z hz => h.2 (x,z) hz rfl⟩
  · rintro ⟨h,k⟩
    refine ⟨h,?_⟩
    rintro ⟨u,v⟩ uv (rfl : u = x)
    exact k _ uv

def meetProbe (a : Cover α) (r : α → α → Prop) [DecidableRel r] (x y : α) :
    Probe (g.Meets r x y) :=
  Probe.someOf (p := fun z => Path r x z ∧ g.Red y z) a fun z =>
    (paths a r x z).both (paths a g.Edge y z)

def verify (a : Cover α) (p q : Table α) (x : α) :
    Probe (p ⊆ q ∧ g.Valid q ∧ g.Safe q ∧ g.Done q x) := by
  have test := Probe.every (p := fun e => g.Meets (g.Allows q) e.1 (g.dev e.1)) q
      fun e => g.meetProbe a _ e.1 (g.dev e.1)
  have safe : Probe (g.Safe q) :=
    test.iff ⟨fun h u v e => h (u,v) e, fun h e he => h _ _ he⟩
  have valid : Probe (g.Valid q) :=
    (Probe.check (∀ e ∈ q, g.Allows q e.1 e.2)).iff
      ⟨fun h u v e => h (u,v) e, fun h e he => h _ _ he⟩
  have first : Probe (g.next x = [] ∨ ∃ y, Fixed q x y) := by
    refine (Probe.check (g.next x = [] ∨ ∃ e ∈ q, e.1 = x)).iff (or_congr Iff.rfl ?_)
    constructor
    · rintro ⟨⟨u,v⟩,e,(rfl : u = x)⟩
      exact ⟨v,e⟩
    · rintro ⟨y,e⟩
      exact ⟨(x,y),e,rfl⟩
  exact (Probe.check (p ⊆ q)).both (valid.both (safe.both
    (first.both (g.meetProbe a (Fixed q) x (g.dev x)))))


abbrev State := {p : Table α // g.Valid p ∧ g.Safe p}

def advance (a : Cover α) (s : g.State) (x : α) :
    {q : Table α // s.val ⊆ q ∧ g.Valid q ∧ g.Safe q ∧ g.Done q x} :=
  Probe.seek (a.prod a).lists (fun q => g.verify a s.val q x) (g.extend s.property.1 s.property.2 x)

omit [DecidableEq α] in
theorem persists {p q : Table α} (h : p ⊆ q) {x} (e : g.Done p x) : g.Done q x := by
  obtain ⟨a,z,r,t⟩ := e
  exact ⟨a.imp_right (fun ⟨y,hy⟩ => ⟨y,h hy⟩),z,r.map (fun _ _ k => h k),t⟩

def batch (a : Cover α) (s : g.State) : (xs : List α) →
    {t : g.State // s.val ⊆ t.val ∧ ∀ x ∈ xs, g.Done t.val x}
  | [] => ⟨s,List.Subset.refl _,by simp⟩
  | x :: xs =>
    let t := batch a s xs
    let q := g.advance a t.val x
    ⟨⟨q.val,q.property.2.1,q.property.2.2.1⟩,
      t.property.1.trans q.property.1,by
        intro u h
        rcases List.mem_cons.mp h with rfl | m
        · exact q.property.2.2.2
        · exact g.persists q.property.1 (t.property.2 u m)⟩

def stages (a : Cover α) : Nat → g.State
  | 0 => ⟨[],by simp [Valid,Fixed],by simp [Safe,Fixed]⟩
  | n+1 => (g.batch a (stages a n) (a.atDepth n)).val

theorem grows (a : Cover α) {n m : Nat} (h : n ≤ m) :
    (g.stages a n).val ⊆ (g.stages a m).val := by
  induction h with
  | refl => exact List.Subset.refl _
  | @step m _ ih => exact ih.trans (g.batch a (g.stages a m) (a.atDepth m)).property.1

def index (a : Cover α) (x : α) : {n // x ∈ a.atDepth n} :=
  Probe.seek ⟨fun n => List.range (n+1), fun k => ⟨k,fun _ h => List.mem_range.mpr (by omega)⟩⟩
    (fun n => .check (x ∈ a.atDepth n))
    (by obtain ⟨k,h⟩ := a.full x; exact ⟨k,h k (Nat.le_refl _)⟩)

def table (a : Cover α) (x : α) := g.stages a ((index a x).val+1)

theorem covered (a : Cover α) (x : α) : g.Done (g.table a x).val x :=
  (g.batch a (g.stages a (index a x).val) (a.atDepth (index a x).val)).property.2 _ (index a x).property

def chooseStep (a : Cover α) (x : α) : α :=
  match (g.table a x).val.find? (fun e => decide (e.1 = x)) with
  | some e => e.2
  | none => x


theorem agreement (a : Cover α) (n : Nat) {x y}
    (e : Fixed (g.stages a n).val x y) : g.chooseStep a x = y := by
  let k := (index a x).val + 1
  have vx := (g.stages a (max k n)).property.1 _ _ (g.grows a (Nat.le_max_right k n) e)
  unfold chooseStep
  split
  next z hz =>
    have m := List.mem_of_find?_eq_some hz
    have h : z.1 = x := of_decide_eq_true
      (List.find?_some (p := fun u : α × α => decide (u.1 = x)) hz)
    have zt : Fixed (g.table a x).val x z.2 := by
      unfold Fixed
      have he : (x,z.2) = z := congrArg (fun u => (u,z.2)) h.symm
      rw [he]; exact m
    exact vx.2 _ (g.grows a (Nat.le_max_left k n) zt)
  next hz =>
    rcases (g.covered a x).1 with norm | ⟨v,h⟩
    · have m := vx.1
      simp [Edge,norm] at m
    · exact (List.find?_eq_none.mp hz (x,v) h (decide_eq_true rfl)).elim

def iterate (f : α → α) (x : α) : Nat → α
  | 0 => x
  | n+1 => f (iterate f x n)

theorem legal (a : Cover α) (x : α) :
    (g.next x = [] ∧ g.chooseStep a x = x) ∨ g.Edge x (g.chooseStep a x) := by
  unfold chooseStep
  split
  next z hz =>
    have m := List.mem_of_find?_eq_some hz
    have h : z.1 = x := of_decide_eq_true
      (List.find?_some (p := fun u : α × α => decide (u.1 = x)) hz)
    have s := ((g.table a x).property.1 z.1 z.2 m).1
    exact .inr (h ▸ s)
  next hz =>
    rcases (g.covered a x).1 with norm | ⟨v,h⟩
    · exact .inl ⟨norm,rfl⟩
    · exact (List.find?_eq_none.mp hz (x,v) h (decide_eq_true rfl)).elim

theorem cofinal (a : Cover α) {x y : α} (r : g.Red x y) :
    ∃ n, g.Red y (iterate (g.chooseStep a) x n) := by
  let F := fun u v => g.chooseStep a u = v
  have full : ∀ u, g.Meets F u (g.dev u) := by
    intro u
    obtain ⟨z,p,q⟩ := (g.covered a u).2
    exact ⟨z,p.map (fun _ _ e => g.agreement a _ e),q⟩
  obtain ⟨z,h,d⟩ := g.relative full r
  have it : ∃ n, iterate (g.chooseStep a) x n = z := by
    apply h.snocInd (motive := fun u => ∃ n, iterate (g.chooseStep a) x n = u) ⟨0,rfl⟩
    rintro u v _ ⟨n,rfl⟩ e
    exact ⟨n+1,e⟩
  obtain ⟨n,hn⟩ := it
  exact ⟨n,hn.symm ▸ d⟩

end System
end FrontierResearch.Cofinal
