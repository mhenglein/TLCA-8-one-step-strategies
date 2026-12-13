import FrontierResearch.Escape
import FrontierResearch.Abstract

/-! A fair schedule of permanent directed meetings. The algorithm
only requires positive certificates. A rule may also certify an exception. -/
namespace FrontierResearch.StrictSchedule
open Cofinal Escape Eff
variable {α : Type}

def Pairable (g : System α) := ∀ {p x y}, g.Valid p → g.Safe p →
  g.Meets g.Edge x y → ∃ q, Merge g p q x y

/-- Extra checks on tables and an optional positive exception. Both are
part of the specification, with no decision procedure for their negations. -/
structure Rule (g : System α) where
  good : Table α → Prop
  skip : α → Prop
  check : ∀ p, Probe (good p)
  except : ∀ x, Probe (skip x)
  start : good []
  extend : ∀ {p x y}, g.Valid p → g.Safe p → good p → g.Meets g.Edge x y →
    ∃ q, (p ⊆ q ∧ g.Valid q ∧ g.Safe q ∧ g.Done q x) ∧ good q ∧
      ((∃ z, Path (Fixed q) x z ∧ Path (Fixed q) y z) ∨ skip x)

abbrev Rule.State {g : System α} (r : Rule g) :=
  {p : Table α // g.Valid p ∧ g.Safe p ∧ r.good p}

def either {P Q : Prop} (a : Probe P) (b : Probe Q) : Probe (P ∨ Q) where
  test n := a.test n || b.test n
  sound n h := (Bool.or_eq_true_iff.mp h).imp (a.sound n) (b.sound n)
  full := by
    rintro (p|q)
    · obtain ⟨n,h⟩ := a.full p
      exact ⟨n,fun m e => Bool.or_eq_true_iff.mpr (.inl (h m e))⟩
    · obtain ⟨n,h⟩ := b.full q
      exact ⟨n,fun m e => Bool.or_eq_true_iff.mpr (.inr (h m e))⟩

variable [DecidableEq α] (g : System α) (a : Cover α) (rule : Rule g)

def query (e : α × α) := g.meetProbe a g.Edge e.1 e.2
def Served (n : Nat) (p : Table α) (e : α × α) :=
  g.Done p e.1 ∧ ((query g a e).test n →
    (∃ z, Path (Fixed p) e.1 z ∧ Path (Fixed p) e.2 z) ∨ rule.skip e.1)

def test (p q : Table α) (x y : α) :=
  (g.verify a p q x).both ((rule.check q).both (either
    (Probe.someOf (p := fun z => Path (Fixed q) x z ∧ Path (Fixed q) y z) a fun z =>
      (paths a (Fixed q) x z).both (paths a (Fixed q) y z)) (rule.except x)))

def target (n : Nat) (e : α × α) :=
  if (query g a e).test n then e.2 else e.1

theorem possible (n : Nat) (s : rule.State) (e : α × α) :
    ∃ q, (s.val ⊆ q ∧ g.Valid q ∧ g.Safe q ∧ g.Done q e.1) ∧ rule.good q ∧
      ((∃ z, Path (Fixed q) e.1 z ∧ Path (Fixed q) (target g a n e) z) ∨ rule.skip e.1) := by
  apply rule.extend s.property.1 s.property.2.1 s.property.2.2
  unfold target
  split
  · exact (query g a e).sound n (by assumption)
  · exact ⟨_,.nil _,.nil _⟩

def request (n : Nat) (s : rule.State) (e : α × α) :
    {t : rule.State // s.val ⊆ t.val ∧ Served g a rule n t.val e} :=
  let q := Probe.seek (a.prod a).lists (fun q => test g a rule s.val q e.1 (target g a n e))
    (possible g a rule n s e)
  ⟨⟨q.val,q.property.1.2.1,q.property.1.2.2.1,q.property.2.1⟩,
    q.property.1.1,q.property.1.2.2.2,fun h => by
      have te : target g a n e = e.2 := if_pos h
      exact (q.property.2.2).imp_left fun ⟨z,u,v⟩ =>
        ⟨z,u,(congrArg (fun w => Path (Fixed q.val) w z) te).mp v⟩⟩

theorem keep {p q : Table α} {n e} (h : Served g a rule n p e) (m : p ⊆ q) :
    Served g a rule n q e := by
  refine ⟨g.persists m h.1,fun k => (h.2 k).imp_left ?_⟩
  rintro ⟨z,u,v⟩
  exact ⟨z,u.map fun _ _ e => m e,v.map fun _ _ e => m e⟩

def batch (rule : Rule g) (n : Nat) (s : rule.State) (l : Table α) :=
  l.foldr (fun e t => (request g a rule n t e).val) s

theorem batch_spec (n : Nat) (s : rule.State) (l : Table α) :
    s.val ⊆ (batch g a rule n s l).val ∧
    ∀ e ∈ l, Served g a rule n (batch g a rule n s l).val e := by
  induction l with
  | nil => exact ⟨List.Subset.refl _,by simp⟩
  | cons x l ih =>
    have k := (request g a rule n (batch g a rule n s l) x).property
    refine ⟨ih.1.trans k.1,?_⟩
    intro e m
    rcases List.mem_cons.mp m with rfl|p
    · exact k.2
    · exact keep g a rule (ih.2 _ p) k.1

def stages (rule : Rule g) : Nat → rule.State
  | 0 => ⟨[],by simp [System.Valid,Fixed],by simp [System.Safe,Fixed],rule.start⟩
  | n+1 => batch g a rule n (stages rule n) ((a.prod a).atDepth n)

abbrev table (n : Nat) := (stages g a rule n).val

theorem grows {n m} (h : n ≤ m) : table g a rule n ⊆ table g a rule m := by
  induction h with
  | refl => exact List.Subset.refl _
  | step _ ih => exact ih.trans (batch_spec g a rule _ _ _).1

def pick (x : α) :=
  (((table g a rule ((System.index a x).val+1)).find?
    (fun e => decide (e.1 = x))).getD (x,x)).2

theorem served {x y} (h : g.Meets g.Edge x y) :
    (∃ n z, Path (Fixed (table g a rule n)) x z ∧ Path (Fixed (table g a rule n)) y z) ∨ rule.skip x := by
  obtain ⟨j,u⟩ := (a.prod a).full (x,y)
  obtain ⟨k,v⟩ := (query g a (x,y)).full h
  let i := max j k
  have ans := ((batch_spec g a rule i (stages g a rule i) ((a.prod a).atDepth i)).2
    (x,y) (u i (Nat.le_max_left _ _))).2 (v i (Nat.le_max_right _ _))
  exact ans.imp_left fun k => ⟨i+1,k⟩

theorem entry (x : α) : (g.next x = [] ∧ pick g a rule x = x) ∨
    ∃ n, Fixed (table g a rule n) x (pick g a rule x) := by
  let i := (System.index a x).val
  have e : x ∈ a.atDepth i := (System.index a x).property
  have h : (x,x) ∈ (a.prod a).atDepth i :=
    List.mem_flatMap.mpr ⟨_,e,List.mem_map.mpr ⟨_,e,rfl⟩⟩
  have m := ((batch_spec g a rule i (stages g a rule i) ((a.prod a).atDepth i)).2
    (x,x) h).1.1
  unfold pick
  generalize he : List.find? _ _ = r
  cases r with
  | none =>
    rcases m with b|⟨y,t⟩
    · exact .inl ⟨b,rfl⟩
    · exact (List.find?_eq_none.mp he (x,y) t (decide_eq_true rfl)).elim
  | some z =>
    have eq : z.1 = x := of_decide_eq_true
      (List.find?_some (p := fun e : α × α => decide (e.1 = x)) he)
    refine .inr ⟨i+1,?_⟩
    have hz : Fixed (table g a rule (i+1)) z.1 z.2 := List.mem_of_find?_eq_some he
    rw [eq] at hz
    exact hz

theorem legal (x : α) : (g.next x = [] ∧ pick g a rule x = x) ∨
    g.Edge x (pick g a rule x) := by
  rcases entry g a rule x with h|⟨n,h⟩
  · exact .inl h
  · exact .inr ((stages g a rule n).property.1 _ _ h).1

theorem follows {x y : α} {n} (e : Fixed (table g a rule n) x y) :
    pick g a rule x = y := by
  rcases entry g a rule x with ⟨h,_⟩|⟨m,t⟩
  · have k := ((stages g a rule n).property.1 _ _ e).1
    simp [System.Edge,h] at k
  · have k := (stages g a rule (max n m)).property.1 x y
      (grows g a rule (Nat.le_max_left n m) e)
    exact k.2 _ (grows g a rule (Nat.le_max_right n m) t)

theorem hits {x z : α} {n} (p : Path (Fixed (table g a rule n)) x z) :
    ∃ i, System.iterate (pick g a rule) x i = z := by
  apply p.snocInd (motive := fun t => ∃ i, System.iterate (pick g a rule) x i = t)
    ⟨0,rfl⟩
  rintro u v _ ⟨i,rfl⟩ h
  exact ⟨i+1,follows g a rule h⟩

theorem cofinal {x y} (r : g.Red x y) :
    ∃ n, g.Red y (System.iterate (pick g a rule) x n) := by
  let F := fun u v => pick g a rule u = v
  have full : ∀ u, g.Meets F u (g.dev u) := by
    intro u
    let i := (System.index a u).val
    have e : u ∈ a.atDepth i := (System.index a u).property
    have h : (u,u) ∈ (a.prod a).atDepth i :=
      List.mem_flatMap.mpr ⟨_,e,List.mem_map.mpr ⟨_,e,rfl⟩⟩
    obtain ⟨z,p,q⟩ := ((batch_spec g a rule i (stages g a rule i)
      ((a.prod a).atDepth i)).2 (u,u) h).1.2
    exact ⟨z,p.map fun _ _ m => follows g a rule (n := i+1) m,q⟩
  obtain ⟨z,h,d⟩ := g.relative full r
  have it : ∃ n, System.iterate (pick g a rule) x n = z := by
    apply h.snocInd (motive := fun u => ∃ n, System.iterate (pick g a rule) x n = u) ⟨0,rfl⟩
    rintro u v _ ⟨n,rfl⟩ e
    exact ⟨n+1,e⟩
  obtain ⟨n,hn⟩ := it
  exact ⟨n,hn.symm ▸ d⟩

end FrontierResearch.StrictSchedule
