import FrontierResearch.CofinalCode

/-! Chain tests and the conditional table extension. In the false branch
there need not be any successful search for a common chain. -/
namespace FrontierResearch.Eff
open Cofinal Chains
variable {σ α : Type} [Numbered α] [DecidableEq α] {a : σ → Nat}
    {u : Cover α} {n : σ → Nat} {p q : σ → Table α} {x y : σ → α}

namespace C

theorem source (hp : C a p) (hx : C a x) :
    C a (fun i => decide (Source (p i) (x i))) := by
  refine (hp.all (g := fun i (e : α × α) => !decide (e.2 = x i))
    ((arg a (α × α)).snd.eq (hx.carry _)).not).truth ?_
  intro i
  simp [Source,Fixed]
  exact ⟨fun h y m => h y _ m rfl,by rintro h u v m (rfl : v = x i); exact h u m⟩

theorem free (hp : C a p) (hx : C a x) :
    C a (fun i => decide (Free (p i) (x i))) := by
  refine (hp.all (g := fun i (e : α × α) => !decide (e.1 = x i))
    ((arg a (α × α)).fst.eq (hx.carry _)).not).truth ?_
  intro i
  simp [Free,Fixed]
  exact ⟨fun h y m => h _ y m rfl,by rintro h u v m (rfl : u = x i); exact h v m⟩

end C

structure Ranked (g : Graph α) [DecidableRel g.edge] : Prop where
  rank : C code g.rank
  edge : ∀ {δ : Type} {b : δ → Nat} {x y : δ → α}, C b x → C b y →
    C b (fun i => decide (g.edge (x i) (y i)))

namespace Ranked
variable {g : Graph α} [DecidableRel g.edge]

theorem link (d : Ranked g) (hp : C a p) (hx : C a x) (hy : C a y) :
    C a (fun i => decide (g.Link (p i) (x i) (y i))) := by
  refine ((d.edge hx hy).and ((hp.singleOut hx hy).and (hp.singleIn hx hy))).truth ?_
  intro i
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · exact fun ⟨e,h,k⟩ => ⟨e,fun v w => h (x i,v) w rfl,fun u w => k (u,y i) w rfl⟩
  · rintro ⟨e,h,k⟩
    refine ⟨e,?_,?_⟩
    · rintro ⟨s,t⟩ m (rfl : s = x i); exact h _ m
    · rintro ⟨s,t⟩ m (rfl : t = y i); exact k _ m

theorem ends (d : Ranked g) (cov : Covered u) (hp : C a p) (hx : C a x) (hn : C a n) :
    C a (fun i => (g.endsTest u (p i) (x i)).test (n i)) := by
  have t := C.arg (extra a α) α
  have h := (C.arg a α).carry α
  have v := (hx.carry α).carry α
  have m := (hp.carry α).carry α
  have j := (hn.carry α).carry α
  let f (z : σ × α) (y : α) := decide (Source (p z.1) z.2) &&
    (decide (g.rank z.2 ≤ g.rank (x z.1)) &&
    ((paths u (Fixed (p z.1)) z.2 (x z.1)).test (n z.1) &&
      ((paths u (Fixed (p z.1)) (x z.1) y).test (n z.1) && decide (Free (p z.1) y))))
  exact (cov hn).any (g := fun i s => (u.atDepth (n i)).any (f (i,s)))
    (((cov hn).carry α).any (g := f)
      ((m.source h).and (((d.rank.eval h).le (d.rank.eval v)).and
        ((C.route cov m h v j).and ((C.route cov m v t j).and (m.free t))))))

theorem good (d : Ranked g) (cov : Covered u) (hp : C a p) (hn : C a n) :
    C a (fun i => (g.goodTest u (p i)).test (n i)) := by
  have t := C.arg a (α × α)
  exact (hp.universal (p := fun i (e : α × α) => g.Link (p i) e.1 e.2)
    (d.link (hp.carry _) t.fst t.snd)).and
    (hp.all (g := fun i (e : α × α) => (g.endsTest u (p i) e.1).test (n i) &&
      (g.endsTest u (p i) e.2).test (n i))
      ((d.ends cov (hp.carry _) t.fst (hn.carry _)).and
       (d.ends cov (hp.carry _) t.snd (hn.carry _))))

theorem served (d : Ranked g) (cov : Covered u) (hp : C a p)
    (hx : C a x) (hy : C a y) (hn : C a n) :
    C a (fun i => (g.servedTest u (p i) (x i) (y i)).test (n i)) := by
  have t := C.arg a α
  have out : ∀ {v : σ → α}, C a v →
      C a (fun i => (u.atDepth (n i)).any fun s => decide (Fixed (p i) (v i) s)) :=
    fun {v} h => (cov hn).any (g := fun i s => decide (Fixed (p i) (v i) s))
      ((hp.carry _).fixed (h.carry _) t)
  have k := d.rank.eval t
  exact (out hx).and ((out hy).and ((cov hn).any (g := fun i s =>
      decide (g.rank s ≤ g.rank (x i)) && (decide (g.rank s ≤ g.rank (y i)) &&
      ((paths u (Fixed (p i)) s (x i)).test (n i) && (paths u (Fixed (p i)) s (y i)).test (n i))))
    ((k.le ((d.rank.eval hx).carry _)).and ((k.le ((d.rank.eval hy).carry _)).and
      ((C.route cov (hp.carry _) t (hx.carry _) (hn.carry _)).and
       (C.route cov (hp.carry _) t (hy.carry _) (hn.carry _)))))))


variable (room : g.Room) {s : σ → g.State} {e : σ → α × α}

theorem advance (d : Ranked g) (cov : Covered u) (hs : C a s)
    (hx : C a x) (hy : C a y) (h : ∀ i, Path g.edge (x i) (y i)) :
    C a (fun i => (g.advance u room (s i).val (s i).property (x i) (y i) (h i)).val) := by
  have w := C.arg (extra a Nat) (Table α)
  have j := (C.arg a Nat).carry (Table α)
  have b := (((hs.val.carry Nat).carry _).subtable w).and
    ((d.good cov w j).and (d.served cov w ((hx.carry Nat).carry _) ((hy.carry Nat).carry _) j))
  exact C.findSeek (Covered.lists (cov.prod cov))
    (fun i q => (Probe.check ((s i).val ⊆ q)).both
      ((g.goodTest u q).both (g.servedTest u q (x i) (y i))))
    (fun i => g.extend room (s i).property (h i)) b

theorem handle (d : Ranked g) (cov : Covered u) (hn : C a n) (hs : C a s) (he : C a e) :
    C a (fun i => (g.handle u room (n i) (s i) (e i)).val) := by
  have k : C a (fun i => g.check u (n i) (e i)) :=
    C.path (r := fun _ => g.edge) cov (by intro δ b k v w _; exact d.edge) he.fst he.snd hn
  apply k.casesBool
  · let D := {i // g.check u (n i) (e i) = true}
    have h (z : D) := (paths u g.edge (e z.val).1 (e z.val).2).sound (n z.val) z.property
    have r := d.advance room cov (hs.reindex Subtype.val)
      (he.fst.reindex Subtype.val) (he.snd.reindex Subtype.val) h
    refine C.ofCode _ (r.num.congr ?_)
    intro z
    rw [Graph.handle, dif_pos z.property]
    rfl
  · refine (hs.reindex Subtype.val).congr ?_
    intro z
    rw [Graph.handle, dif_neg (by simp [z.property])]

omit [Numbered α] in
theorem batch_eq (n : Nat) (s : g.State) (l : Table α) :
    (g.batch u room n s l).val =
      l.foldr (fun e t => (g.handle u room n t e).val) s := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    exact congrArg (fun t => (g.handle u room n t e).val) ih

theorem stages (d : Ranked g) (cov : Covered u) (hn : C a n) :
    C a (fun i => g.stages u room (n i)) := by
  apply C.loop (g.stages u room) hn
  intro δ b i hi h
  have t := C.arg b ((α × α) × g.State)
  exact (((cov.prod cov) hi).foldr
    (g := fun j e s => (g.handle u room (i j) s e).val) h
    (d.handle room cov (hi.carry _) t.snd t.fst)).congr
      fun _ => (batch_eq room _ _ _).symm

theorem successor (d : Ranked g) (cov : Covered u) (hx : C a x) :
    C a (fun i => g.E u room (x i)) := by
  let f (i : σ) (y : α) := Probe.someOf (p := fun j => Fixed (g.stages u room j).val (x i) y)
    Graph.nums fun _ => .check _
  have h (i) : ∃ y, ∃ j, Fixed (g.stages u room j).val (x i) y := by
    obtain ⟨k,⟨t,b⟩,_⟩ := g.covered u room (.nil (x i))
    exact ⟨t,k,b⟩
  apply C.findSeek cov f h
  have n := (C.arg a Nat).carry α
  exact (Covered.nums n).any (g := fun (z : (σ × Nat) × α) j =>
    decide (Fixed (g.stages u room j).val (x z.1.1) z.2))
    ((d.stages room cov (C.arg _ Nat)).val.fixed (((hx.carry Nat).carry α).carry Nat)
      ((C.arg _ α).carry Nat))

end Ranked
end FrontierResearch.Eff
