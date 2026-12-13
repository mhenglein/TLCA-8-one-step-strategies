import FrontierResearch.PathCode

/-! Programs for the cofinal table construction. -/
namespace FrontierResearch.Eff
open Cofinal
variable {σ α : Type} [Numbered α] [DecidableEq α] {a : σ → Nat}
  {x y : σ → α} {n : σ → Nat} {p q : σ → Table α}

namespace C

theorem singleOut (hp : C a p) (hx : C a x) (hy : C a y) :
    C a (fun i => decide (∀ e ∈ p i, e.1 = x i → e.2 = y i)) := by
  have t := arg a (α × α)
  exact (hp.all (g := fun i (e : α × α) => !decide (e.1 = x i) || decide (e.2 = y i))
    ((t.fst.eq (hx.carry _)).not.or (t.snd.eq (hy.carry _)))).truth fun i => by
      simp [Decidable.imp_iff_not_or]

theorem singleIn (hp : C a p) (hx : C a x) (hy : C a y) :
    C a (fun i => decide (∀ e ∈ p i, e.2 = y i → e.1 = x i)) := by
  have t := arg a (α × α)
  exact (hp.all (g := fun i (e : α × α) => !decide (e.2 = y i) || decide (e.1 = x i))
    ((t.snd.eq (hy.carry _)).not.or (t.fst.eq (hx.carry _)))).truth fun i => by
      simp [Decidable.imp_iff_not_or]

theorem subtable (hp : C a p) (hq : C a q) :
    C a (fun i => decide (p i ⊆ q i)) := by
  have t := arg a (α × α)
  exact (hp.all (g := fun i (e : α × α) => decide (Fixed (q i) e.1 e.2))
    ((hq.carry _).fixed t.fst t.snd)).truth fun i => by
      rw [List.all_eq_true]
      exact ⟨fun h _ m => of_decide_eq_true (h _ m),fun h _ m => decide_eq_true (h m)⟩

end C

structure Development (g : System α) : Prop where
  next : C code g.next
  dev : C code g.dev

namespace Development
variable {g : System α} {u : Cover α}

theorem edge (d : Development g) (hx : C a x) (hy : C a y) :
    C a (fun i => decide (g.Edge (x i) (y i))) := hy.memL (d.next.eval hx)

theorem allows (d : Development g) (hp : C a p) (hx : C a x) (hy : C a y) :
    C a (fun i => decide (g.Allows (p i) (x i) (y i))) := by
  refine ((d.edge hx hy).and (hp.singleOut hx hy)).truth ?_
  intro i
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · exact fun h => ⟨h.1,fun z hz => h.2 (x i,z) hz rfl⟩
  · rintro ⟨e,h⟩
    refine ⟨e,?_⟩
    rintro ⟨s,t⟩ m (rfl : s = x i)
    exact h _ m

theorem meet {r : σ → α → α → Prop} [∀ i, DecidableRel (r i)]
    (d : Development g) (cov : Covered u) (hr : Rel a r) (hx : C a x)
    (hy : C a y) (hn : C a n) :
    C a (fun i => (g.meetProbe u (r i) (x i) (y i)).test (n i)) := by
  have l : Rel (extra a α) (fun z : σ × α => r z.1) := by
    intro δ b k s t h
    exact hr (fun j => (k j).1) (C.left.rebase h)
  have e : Rel (extra a α) (fun _ => g.Edge) := by
    intro δ b k s t _
    exact d.edge
  apply (cov hn).any (g := fun i z =>
    (paths u (r i) (x i) z).test (n i) && (paths u g.Edge (y i) z).test (n i))
  exact (C.path cov l (hx.carry _) (C.arg a α) (hn.carry _)).and
    (C.path cov e (hy.carry _) (C.arg a α) (hn.carry _))

theorem verify (d : Development g) (cov : Covered u) (hp : C a p)
    (hq : C a q) (hx : C a x) (hn : C a n) :
    C a (fun i => (g.verify u (p i) (q i) (x i)).test (n i)) := by
  have t := C.arg a (α × α)
  have valid := hq.universal (p := fun i (e : α × α) => g.Allows (q i) e.1 e.2)
    (d.allows (hq.carry _) t.fst t.snd)
  have rel : Rel (extra a (α × α)) (fun z : σ × α × α => g.Allows (q z.1)) := by
    intro δ b k s w h
    exact d.allows (hq.onArgs (r := fun j => (k j).1) (C.left.rebase h))
  have safe := hq.all (g := fun i (e : α × α) =>
    (g.meetProbe u (g.Allows (q i)) e.1 (g.dev e.1)).test (n i))
    (d.meet cov rel t.fst (d.dev.eval t.fst) (hn.carry _))
  have first := ((d.next.eval hx).eq (C.const _ [])).or
    (hq.existential (p := fun i (e : α × α) => e.1 = x i) (t.fst.eq (hx.carry _)))
  have fst : C a (fun i => decide (g.next (x i) = [] ∨ ∃ e ∈ q i, e.1 = x i)) :=
    first.truth fun i => by simp
  exact (hp.subtable hq).and (valid.and (safe.and (fst.and
    (d.meet cov hq.fixedRel hx (d.dev.eval hx) hn))))


def update (g : System α) (u : Cover α) (x : α) (s : g.State) : g.State :=
  let t := g.advance u s x
  ⟨t.val,t.property.2.1,t.property.2.2.1⟩

theorem advance (d : Development g) (cov : Covered u) {s : σ → g.State}
    (hs : C a s) (hx : C a x) :
    C a (fun i => update g u (x i) (s i)) := by
  have t := C.arg a Nat
  have w := C.arg (extra a Nat) (Table α)
  have b := d.verify cov ((hs.val.carry Nat).carry _) w ((hx.carry Nat).carry _) (t.carry _)
  exact C.ofCode _ (C.findSeek (Covered.lists (cov.prod cov))
    (fun i q => g.verify u (s i).val q (x i))
    (fun i => g.extend (s i).property.1 (s i).property.2 (x i)) b).num

omit [Numbered α] in
theorem batch_eq (s : g.State) (l : List α) :
    (g.batch u s l).val = l.foldr (update g u) s := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    exact congrArg (update g u x) ih

theorem stages (d : Development g) (cov : Covered u) (hn : C a n) :
    C a (fun i => g.stages u (n i)) := by
  apply C.loop (g.stages u) hn
  intro δ b i hi h
  have t := C.arg b (α × g.State)
  exact ((cov hi).foldr (g := fun _ => update g u) h (d.advance cov t.snd t.fst)).congr
    fun _ => (batch_eq _ _).symm

theorem index (cov : Covered u) (hx : C a x) :
    C a (fun i => (System.index u (x i)).val) := by
  exact C.findSeek Covered.nums
    (fun i j => Probe.check (x i ∈ u.atDepth j))
    (fun i => by obtain ⟨k,h⟩ := u.full (x i); exact ⟨k,h k (Nat.le_refl _)⟩)
    (((hx.carry Nat).carry Nat).memL (cov (C.arg _ Nat)))

theorem choose (d : Development g) (cov : Covered u) (hx : C a x) :
    C a (fun i => g.chooseStep u (x i)) := by
  have t := (d.stages cov (index cov hx).succ).val
  have e := t.find? (g := fun i (e : α × α) => decide (e.1 = x i))
    ((C.arg a (α × α)).fst.eq (hx.carry _))
  refine (e.getD (hx.pair hx)).snd.congr ?_
  intro i
  unfold System.chooseStep System.table
  split <;> rename_i h <;> rw [h] <;> rfl

end Development
end FrontierResearch.Eff
