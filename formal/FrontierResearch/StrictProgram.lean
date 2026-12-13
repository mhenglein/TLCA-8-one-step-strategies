import FrontierResearch.StrictSchedule

/-! Effective search for a permanent meeting under the extension hypothesis.
No oracle for the hypothesis occurs in the numerical algorithm. -/
namespace FrontierResearch.StrictSchedule
open Cofinal Escape Eff
variable {α : Type} [DecidableEq α] [Numbered α] {g : System α} {a : Cover α}
  (pairable : Pairable g) {δ : Type} {b n : δ → Nat} {s : δ → g.State} {e : δ → α × α}

theorem testCode (d : Development g) (cov : Covered a) {p q : δ → Table α}
    (hp : C b p) (hq : C b q) (he : C b e) (hn : C b n) :
    C b (fun i => (test g a (p i) (q i) (e i)).test (n i)) := by
  have t := C.arg b α
  exact (d.verify cov hp hq he.fst hn).and ((cov hn).any (g := fun i z =>
    (paths a (Fixed (q i)) (e i).1 z).test (n i) &&
    (paths a (Fixed (q i)) (e i).2 z).test (n i))
    ((C.route cov (hq.carry _) (he.fst.carry _) t (hn.carry _)).and
     (C.route cov (hq.carry _) (he.snd.carry _) t (hn.carry _))))

theorem found (d : Development g) (cov : Covered a) (hs : C b s) (he : C b e)
    (h : ∀ i, g.Meets g.Edge (e i).1 (e i).2) :
    C b (fun i => (Probe.seek (a.prod a).lists (fun q => test g a (s i).val q (e i))
      (possible g pairable (s i) (e i) (h i))).val) :=
  C.findSeek (Covered.lists (cov.prod cov))
    (fun i q => test g a (s i).val q (e i))
    (fun i => possible g pairable (s i) (e i) (h i))
    (testCode d cov ((hs.val.carry Nat).carry _) (C.arg (extra b Nat) (Table α))
      ((he.carry Nat).carry _) ((C.arg b Nat).carry _))

theorem requestCode (d : Development g) (cov : Covered a) (hn : C b n)
    (hs : C b s) (he : C b e) :
    C b (fun i => (request g a pairable (n i) (s i) (e i)).val) := by
  have k : C b (fun i => (query g a (e i)).test (n i)) :=
    d.meet (r := fun _ => g.Edge) cov (by intro δ b k v w _; exact d.edge) he.fst he.snd hn
  apply k.casesBool
  · let D := {i // (query g a (e i)).test (n i) = true}
    have h (z : D) := (query g a (e z.val)).sound (n z.val) z.property
    have r := found pairable d cov (hs.reindex Subtype.val) (he.reindex Subtype.val) h
    refine C.ofCode _ (r.num.congr ?_)
    intro z
    unfold request
    rw [dif_pos z.property]
    rfl
  · refine (d.advance cov (hs.reindex Subtype.val) (he.fst.reindex Subtype.val)).congr ?_
    intro z
    unfold request
    rw [dif_neg (by simp [z.property])]
    rfl

theorem stagesCode (d : Development g) (cov : Covered a) (hn : C b n) :
    C b (fun i => stages g a pairable (n i)) := by
  apply C.loop (stages g a pairable) hn
  intro σ c j hj h
  have t := C.arg c ((α × α) × g.State)
  exact ((cov.prod cov) hj).foldr
    (g := fun i e s => (request g a pairable (j i) s e).val) h
    (requestCode pairable d cov (hj.carry _) t.snd t.fst)

theorem pickCode (d : Development g) (cov : Covered a) {x : δ → α} (hx : C b x) :
    C b (fun i => pick g a pairable (x i)) := by
  have t := (stagesCode pairable d cov (Development.index cov hx).succ).val
  have v := t.find? (g := fun i (e : α × α) => decide (e.1 = x i))
    ((C.arg b (α × α)).fst.eq (hx.carry _))
  exact (v.getD (hx.pair hx)).snd

def Directed (g : System α) (f : α → α) :=
  (∀ x, (g.next x = [] ∧ f x = x) ∨ g.Edge x (f x)) ∧
  ∀ x y, g.Meets g.Edge x y → ∃ i j, System.iterate f x i = System.iterate f y j

include pairable in
theorem strategy (d : Development g) (cov : Covered a) (onto : ∀ n, ∃ x : α, code x = n) :
    ∃ f, Rewriting.Total f ∧ Directed g f := by
  refine ⟨_,Rewriting.total onto (pickCode pairable d cov (C.id α)),legal g a pairable,?_⟩
  intro x y h
  obtain ⟨_,_,u,v⟩ := served g a pairable h
  obtain ⟨i,r⟩ := hits g a pairable u
  obtain ⟨j,t⟩ := hits g a pairable v
  exact ⟨i,j,r.trans t.symm⟩

theorem simple (h : ∀ x, Simple g x) (d : Development g) (cov : Covered a)
    (onto : ∀ n, ∃ x : α, code x = n) : ∃ f, Rewriting.Total f ∧ Directed g f :=
  strategy (fun {_ x _} v s m => merge g v s (h x) m) d cov onto

end FrontierResearch.StrictSchedule
