import FrontierResearch.EndMeet

/-! A sufficient geometric hypothesis on classes with infinitely many
periodic terms. The proof only invokes it for finite forbidden sets.
None of those invocations enters the numerical program. -/
namespace FrontierResearch.Ends
open Beta Strategy Cofinal Protect Tail Block
open Ray (stage targets Repeats develops)

variable {p q : Table Tm} {x y z u v w t : Tm} {n k : Nat}
variable {l m : List Tm}
open DirectedReturn

def Infinite (x : Tm) := ∀ l : List Tm, ∃ t, Same G x t ∧ Periodic t ∧ t ∉ l

abbrev Avoid (l : List Tm) := Path (fun u v => G.Edge u v ∧ u ∉ l)

def Most (x : Tm) (P : Tm → Prop) := Almost (fun t => Same G x t → Periodic t → P t)

def Exit (x : Tm) (l : List Tm) (u : Tm) :=
  u ∉ l ∧ Most x (Avoid l u)

/-- The destination may be in the forbidden list only for an empty
path or at its last step. Adding the list to the finite exceptions
excludes these destinations as well. -/
def EscapeAt (x : Tm) := ∀ l, ∃ s, Same G x s ∧ Periodic s ∧ Exit x l s

def EscapeCondition := ∀ x, Infinite x → EscapeAt x

theorem Exit.weaken (h : Exit x m u) (i : l ⊆ m) : Exit x l u :=
  ⟨fun k => h.1 (i k),Almost.imp h.2 fun _ f e d =>
    (f e d).map fun _ _ k => ⟨k.1,fun j => k.2 (i j)⟩⟩

theorem Exit.prepend (e : G.Edge u v) (k : u ∉ l) (h : Exit x l v) : Exit x l u :=
  ⟨k,Almost.imp h.2 fun _ f a d => .cons ⟨e,k⟩ (f a d)⟩

theorem choose (c : EscapeAt x) (l : List Tm)
    {P : Tm → Prop} (h : Most x P) : ∃ s, Same G x s ∧ Periodic s ∧ Exit x l s ∧ P s := by
  obtain ⟨m,f⟩ := h
  obtain ⟨s,b,d,g⟩ := c (l ++ m)
  exact ⟨s,b,d,g.weaken (fun _ k => List.mem_append.mpr (.inl k)),
    f s (fun j => g.1 (List.mem_append.mpr (.inr j))) b d⟩

/-- On the way to an exit, stop at the first such vertex. No vertex
with this property receives a new assignment. -/
theorem walk (h : Hub p q x y u) (r : Recurrent G u)
    (f : ∀ t, Exit x l t → Free q t)
    (s : Avoid (p.map Prod.fst) u v) (d : Exit x l v) :
    ∃ k w, Hub p k x y w ∧ Recurrent G w ∧ Exit x l w ∧ ∀ t, Exit x l t → Free k t := by
  induction s generalizing q with
  | nil => exact ⟨q,_,h,r,d,f⟩
  | @cons i j _ e _ ih =>
    by_cases a : Exit x l i
    · exact ⟨q,_,h,r,a,f⟩
    have free : Free p i := fun z g => e.2 (List.mem_map.mpr ⟨(i,z),g,rfl⟩)
    obtain ⟨k,b,g⟩ := h.push free e.1
    apply ih b (hereditary G r (.one e.1)) _ d
    intro t et w m
    rcases g _ _ m with o|⟨rfl,rfl⟩
    · exact f _ et _ o
    exact a et

theorem enter (f : ∀ t, Exit x l t → Free q t) (s : Avoid l u v)
    (d : Exit x l v) : Exit x l u ∧ Route q u v := by
  induction s with
  | nil => exact ⟨d,.nil _⟩
  | cons e _ ih =>
    obtain ⟨g,r⟩ := ih d
    have b := g.prepend e.1 e.2
    exact ⟨b,.cons ⟨e.1,fun _ m => (f _ b _ m).elim⟩ r⟩

/-- Choose one more exit avoiding the final table. All vertices on
the path to it are themselves exits for the earlier forbidden list.
The prefix installed by walk therefore cannot obstruct the path. -/
theorem restore (c : EscapeAt x) (d : Exit x l w)
    (f : ∀ t, Exit x l t → Free q t) : Most x (Route q w) := by
  obtain ⟨s,_,_,g,r⟩ := choose c (l ++ q.map Prod.fst) d.2
  have h := (enter f r (g.weaken (fun _ k => List.mem_append.mpr (.inl k)))).2
  apply Almost.imp g.2
  intro t j b m
  apply h.trans
  exact (j b m).map fun i _ e => ⟨e.1,fun z k =>
    (e.2 (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(i,z),k,rfl⟩)))).elim⟩

theorem escape (c : EscapeAt x) (h : Hub p q x y u)
    (r : Periodic u) (d : Exit x (p.map Prod.fst) u) :
    ∃ k w, Hub p k x y w ∧ Recurrent G w ∧ w ≠ x ∧ Most x (Route k w) := by
  let l := x :: q.map Prod.fst
  obtain ⟨s,_,_,g,t⟩ := choose c l d.2
  have f : ∀ v, Exit x l v → Free q v :=
    fun v e z m => e.1 (.tail _ (List.mem_map.mpr ⟨(v,z),m,rfl⟩))
  obtain ⟨k,w,b,j,v,free⟩ := walk h r.recurs f t g
  exact ⟨k,w,b,j,fun e => v.1 (List.mem_cons.mpr (.inl e)),restore c v free⟩

end FrontierResearch.Ends
