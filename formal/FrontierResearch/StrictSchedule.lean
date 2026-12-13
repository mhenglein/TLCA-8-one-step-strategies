import FrontierResearch.Escape
import FrontierResearch.Abstract

/-! A fair schedule of permanent directed meetings. The algorithm does
not try to decide whether a descendant can return. -/
namespace FrontierResearch.StrictSchedule
open Cofinal Escape Eff
variable {α : Type}

def Pairable (g : System α) := ∀ {p x y}, g.Valid p → g.Safe p →
  g.Meets g.Edge x y → ∃ q, Merge g p q x y

variable [DecidableEq α] (g : System α) (a : Cover α)

def query (e : α × α) := g.meetProbe a g.Edge e.1 e.2
def Served (n : Nat) (p : Table α) (e : α × α) :=
  g.Done p e.1 ∧ ((query g a e).test n → ∃ z, Path (Fixed p) e.1 z ∧ Path (Fixed p) e.2 z)

def test (p q : Table α) (e : α × α) :=
  (g.verify a p q e.1).both (Probe.someOf (p := fun z =>
    Path (Fixed q) e.1 z ∧ Path (Fixed q) e.2 z) a fun z =>
    (paths a (Fixed q) e.1 z).both (paths a (Fixed q) e.2 z))

variable (pairable : Pairable g)
omit [DecidableEq α] in
include pairable in
theorem possible (s : g.State) (e : α × α) (h : g.Meets g.Edge e.1 e.2) :
    ∃ q, (s.val ⊆ q ∧ g.Valid q ∧ g.Safe q ∧ g.Done q e.1) ∧
      ∃ z, Path (Fixed q) e.1 z ∧ Path (Fixed q) e.2 z := by
  obtain ⟨p,k,v,b,d⟩ := g.extend s.property.1 s.property.2 e.1
  obtain ⟨q,m,u,w,r⟩ := pairable v b h
  exact ⟨q,⟨k.trans m,u,w,g.persists m d⟩,r⟩

def request (pairable : Pairable g) (n : Nat) (s : g.State) (e : α × α) :
    {t : g.State // s.val ⊆ t.val ∧ Served g a n t.val e} :=
  if h : (query g a e).test n then
    let q := Probe.seek (a.prod a).lists (fun q => test g a s.val q e)
      (possible g pairable s e ((query g a e).sound n h))
    ⟨⟨q.val,q.property.1.2.1,q.property.1.2.2.1⟩,
      q.property.1.1,q.property.1.2.2.2,fun _ => q.property.2⟩
  else
    let q := g.advance a s e.1
    ⟨⟨q.val,q.property.2.1,q.property.2.2.1⟩,q.property.1,q.property.2.2.2,fun t => (h t).elim⟩

theorem keep {p q : Table α} {n e} (h : Served g a n p e) (m : p ⊆ q) :
    Served g a n q e := by
  refine ⟨g.persists m h.1,fun k => ?_⟩
  obtain ⟨z,u,v⟩ := h.2 k
  exact ⟨z,u.map fun _ _ e => m e,v.map fun _ _ e => m e⟩

def batch (pairable : Pairable g) (n : Nat) (s : g.State) (l : Table α) :=
  l.foldr (fun e t => (request g a pairable n t e).val) s

theorem batch_spec (n : Nat) (s : g.State) (l : Table α) :
    s.val ⊆ (batch g a pairable n s l).val ∧
    ∀ e ∈ l, Served g a n (batch g a pairable n s l).val e := by
  induction l with
  | nil => exact ⟨List.Subset.refl _,by simp⟩
  | cons x l ih =>
    have k := (request g a pairable n (batch g a pairable n s l) x).property
    refine ⟨ih.1.trans k.1,?_⟩
    intro e m
    rcases List.mem_cons.mp m with rfl|p
    · exact k.2
    · exact keep g a (ih.2 _ p) k.1

def stages (pairable : Pairable g) : Nat → g.State
  | 0 => g.stages a 0
  | n+1 => batch g a pairable n (stages pairable n) ((a.prod a).atDepth n)

abbrev table (n : Nat) := (stages g a pairable n).val

theorem grows {n m} (h : n ≤ m) : table g a pairable n ⊆ table g a pairable m := by
  induction h with
  | refl => exact List.Subset.refl _
  | step _ ih => exact ih.trans (batch_spec g a pairable _ _ _).1

def pick (x : α) :=
  (((table g a pairable ((System.index a x).val+1)).find?
    (fun e => decide (e.1 = x))).getD (x,x)).2

theorem served {x y} (h : g.Meets g.Edge x y) :
    ∃ n z, Path (Fixed (table g a pairable n)) x z ∧ Path (Fixed (table g a pairable n)) y z := by
  obtain ⟨j,u⟩ := (a.prod a).full (x,y)
  obtain ⟨k,v⟩ := (query g a (x,y)).full h
  let i := max j k
  exact ⟨i+1,((batch_spec g a pairable i (stages g a pairable i) ((a.prod a).atDepth i)).2
    (x,y) (u i (Nat.le_max_left _ _))).2 (v i (Nat.le_max_right _ _))⟩

theorem entry (x : α) : (g.next x = [] ∧ pick g a pairable x = x) ∨
    ∃ n, Fixed (table g a pairable n) x (pick g a pairable x) := by
  let i := (System.index a x).val
  have e : x ∈ a.atDepth i := (System.index a x).property
  have h : (x,x) ∈ (a.prod a).atDepth i :=
    List.mem_flatMap.mpr ⟨_,e,List.mem_map.mpr ⟨_,e,rfl⟩⟩
  have m := ((batch_spec g a pairable i (stages g a pairable i) ((a.prod a).atDepth i)).2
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
    have hz : Fixed (table g a pairable (i+1)) z.1 z.2 := List.mem_of_find?_eq_some he
    rw [eq] at hz
    exact hz

theorem legal (x : α) : (g.next x = [] ∧ pick g a pairable x = x) ∨
    g.Edge x (pick g a pairable x) := by
  rcases entry g a pairable x with h|⟨n,h⟩
  · exact .inl h
  · exact .inr ((stages g a pairable n).property.1 _ _ h).1

theorem follows {x y : α} {n} (e : Fixed (table g a pairable n) x y) :
    pick g a pairable x = y := by
  rcases entry g a pairable x with ⟨h,_⟩|⟨m,t⟩
  · have k := ((stages g a pairable n).property.1 _ _ e).1
    simp [System.Edge,h] at k
  · have k := (stages g a pairable (max n m)).property.1 x y
      (grows g a pairable (Nat.le_max_left n m) e)
    exact k.2 _ (grows g a pairable (Nat.le_max_right n m) t)

theorem hits {x z : α} {n} (p : Path (Fixed (table g a pairable n)) x z) :
    ∃ i, System.iterate (pick g a pairable) x i = z := by
  apply p.snocInd (motive := fun t => ∃ i, System.iterate (pick g a pairable) x i = t)
    ⟨0,rfl⟩
  rintro u v _ ⟨i,rfl⟩ h
  exact ⟨i+1,follows g a pairable h⟩

end FrontierResearch.StrictSchedule
