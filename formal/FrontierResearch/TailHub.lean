import FrontierResearch.TailReach

/-! Collect all relevant fixed paths and move their common end forward.
Only the step at the old endpoint changes, and that step must be free
in the original table. -/
namespace FrontierResearch.Tail
open Beta Cofinal Protect DirectedReturn Escape
variable {x y z u v t : Tm} {p q : Table Tm}

structure Hub (p q : Table Tm) (x y z : Tm) : Prop where
  sub : p ⊆ q
  valid : G.Valid q
  near : Local G p q x
  all : Collected G q x z
  first : Path (Fixed q) x z
  second : Path (Fixed q) y z

theorem Hub.same (a : Hub p q x y z) : Same G x z :=
  down G (a.first.map fun _ _ e => (a.valid _ _ e).1)

theorem outside (l : Local G p q x) (e : ¬ Same G x u) (r : Route p u v) :
    Route q u v := by
  induction r with
  | nil => exact .nil _
  | @cons a b _ k _ ih =>
    have keep (w) (m : Fixed q a w) : Fixed p a w :=
      Classical.byContradiction fun f => e (l _ ⟨w,m,f⟩)
    exact .cons ⟨k.1,fun w m => k.2 _ (keep _ m)⟩
      (ih fun h => e (tr G h (sym G (down G (.one k.1)))))

theorem Hub.safe (a : Hub p q x y z) (s : G.Safe p) (r : Recurrent G z) :
    G.Safe q := by
  intro u v m
  by_cases e : Same G x u
  · exact ⟨z,(a.all _ _ m e).map a.valid,reaches G r (tr G
      (sym G (down G (G.develops u))) (tr G (sym G e) a.same))⟩
  obtain ⟨w,i,j⟩ := G.reachDev s u
  exact ⟨w,outside a.near e i,j⟩

theorem gather (hp : G.Valid p) (r : ∀ u ∈ x :: y :: p.map Prod.fst, Same G x u →
    Route p u z) (xy : Same G x y) : ∃ q, Hub p q x y z := by
  obtain ⟨q,_,b,e,_⟩ := attachList G (p := p) (q := p)
    ⟨List.Subset.refl _,hp,fun _ ⟨_,k,n⟩ => (n k).elim⟩ (.nil z) _ r
  have a := e x List.mem_cons_self (refl G _)
  refine ⟨q,b.sub,b.valid,?_,?_,a,e y (.tail _ (.head _)) xy⟩
  · intro u n
    exact ⟨z,a.map fun _ _ m => (b.valid _ _ m).1,
      (b.paths _ n).map fun _ _ m => (b.valid _ _ m).1⟩
  intro u v m s
  by_cases old : Fixed p u v
  · exact e u (.tail _ (.tail _ (List.mem_map.mpr ⟨(u,v),old,rfl⟩))) s
  exact b.paths _ ⟨v,m,old⟩

/-- Moving the endpoint may require replacing a temporary edge, never
an entry of the input table. Any path hitting the endpoint can stop. -/
theorem Hub.push (a : Hub p q x y z) (fr : Free p z) (e : G.Edge z t) :
    ∃ k, Hub p k x y t ∧ ∀ i j, Fixed k i j → Fixed q i j ∨ (i = z ∧ j = t) := by
  let k := (z,t) :: q.filter (fun w => decide (w.1 ≠ z))
  have mem (i j) : Fixed k i j ↔ (i = z ∧ j = t) ∨ Fixed q i j ∧ i ≠ z := by
    simp [k,Fixed]
  have sub : p ⊆ k := by
    rintro ⟨i,j⟩ h
    exact (mem _ _).mpr (.inr ⟨a.sub h,fun r => fr j (r ▸ h)⟩)
  have step : Fixed k z t := (mem _ _).mpr (.inl ⟨rfl,rfl⟩)
  have go {i} (m : Path (Fixed q) i z) : Path (Fixed k) i t := by
    suffices ∀ j, Path (Fixed q) i j → j = z → Path (Fixed k) i t from this _ m rfl
    clear m
    intro j h
    induction h with
    | nil => rintro rfl; exact .one step
    | @cons b c _ l _ ih =>
      intro r
      by_cases eq : b = z
      · exact eq.symm ▸ Path.one step
      exact .cons ((mem _ _).mpr (.inr ⟨l,eq⟩)) (ih r)
  refine ⟨k,⟨sub,?_,?_,?_,go a.first,go a.second⟩,?_⟩
  · intro i j m
    rcases (mem i j).mp m with ⟨rfl,rfl⟩|⟨u,n⟩
    · exact ⟨e,fun w h => ((mem _ _).mp h).elim And.right fun b => (b.2 rfl).elim⟩
    exact ⟨(a.valid _ _ u).1,fun w h => (a.valid _ _ u).2 _ (((mem _ _).mp h).resolve_left
      fun b => n b.1).1⟩
  · rintro i ⟨j,m,o⟩
    rcases (mem i j).mp m with ⟨rfl,rfl⟩|b
    · exact a.same
    exact a.near i ⟨j,b.1,o⟩
  · intro i j m s
    rcases (mem i j).mp m with ⟨rfl,rfl⟩|b
    · exact .one step
    exact go (a.all i j b.1 s)
  intro i j m
  exact ((mem i j).mp m).elim Or.inr (fun h => .inl h.1)

variable (h : Guide)

/-- Every earlier position may either follow the guide to the target
or meet a key whose installed path gives the stated detour. -/
theorem chase (n : Nat) (e : Same G x u)
    (keys : ∀ i j, Fixed q i j → Same G x i → Route q i (atN h u n)) :
    Route q u (atN h u n) := by
  induction n generalizing u with
  | zero => exact .nil _
  | succ n ih =>
    by_cases a : ∃ j, Fixed q u j
    · obtain ⟨j,m⟩ := a
      exact keys u j m e
    have eq : atN h u (n+1) = atN h (h.f u) n := by rw [Nat.add_comm,add]; rfl
    rw [eq] at keys ⊢
    exact (walk h (p := q) (x := u) fun _ m => a ⟨_,m⟩).trans
      (ih (tr G e (down G (redAt h u 1))) keys)

def Target (q : Table Tm) (x z : Tm) :=
  ∀ u, Same G x u → ∃ k, Route q z (atN h u (k+1))

theorem Hub.good (a : Hub p q x y z) (g : Good h p) (tgt : Target h q x z) :
    Good h q := by
  rintro ⟨u,v⟩ m
  by_cases e : Same G x u
  · obtain ⟨k,toK⟩ := tgt u e
    refine ⟨k,fun i hi => ?_⟩
    have eq : atN h u (k+1) = atN h (atN h u i) (k+1-i) := by
      rw [← add,show i+(k+1-i) = k+1 by omega]
    change Route q (atN h u i) (atN h u (k+1))
    rw [eq]
    apply chase h _ (tr G e (down G (redAt h u i)))
    intro j w d s
    rw [← eq]
    exact ((a.all j w d s).map a.valid).trans toK
  have old : Fixed p u v := Classical.byContradiction fun n => e (a.near u ⟨v,m,n⟩)
  obtain ⟨k,b⟩ := g (u,v) old
  exact ⟨k,fun i j => outside a.near
    (fun r => e (tr G r (sym G (down G (redAt h u i))))) (b i j)⟩

end FrontierResearch.Tail
