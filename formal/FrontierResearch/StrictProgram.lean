import FrontierResearch.StrictSchedule

/-! Effective search for a permanent meeting under the extension hypothesis.
No oracle for the hypothesis occurs in the numerical algorithm. -/
namespace FrontierResearch.StrictSchedule
open Cofinal Escape Eff
variable {α : Type} [DecidableEq α] [Numbered α] {g : System α} {a : Cover α}
  (rule : Rule g) {δ : Type} {b n : δ → Nat} {s : δ → rule.State} {e : δ → α × α}

/-- Uniform programs for the two additional finite tests. -/
structure Checks (r : Rule g) : Prop where
  good : ∀ {δ : Type} {b n : δ → Nat} {p : δ → Table α}, C b p → C b n →
    C b (fun i => (r.check (p i)).test (n i))
  skip : ∀ {δ : Type} {b n : δ → Nat} {x : δ → α}, C b x → C b n →
    C b (fun i => (r.except (x i)).test (n i))

variable (ok : Checks rule)
include ok in
theorem testCode (d : Development g) (cov : Covered a) {p q : δ → Table α} {x y : δ → α}
    (hp : C b p) (hq : C b q) (hx : C b x) (hy : C b y) (hn : C b n) :
    C b (fun i => (test g a rule (p i) (q i) (x i) (y i)).test (n i)) := by
  have t := C.arg b α
  have meet := (cov hn).any (g := fun i z =>
    (paths a (Fixed (q i)) (x i) z).test (n i) &&
    (paths a (Fixed (q i)) (y i) z).test (n i))
    ((C.route cov (hq.carry _) (hx.carry _) t (hn.carry _)).and
     (C.route cov (hq.carry _) (hy.carry _) t (hn.carry _)))
  exact (d.verify cov hp hq hx hn).and ((ok.good hq hn).and (meet.or (ok.skip hx hn)))

include ok in
theorem requestCode (d : Development g) (cov : Covered a) (hn : C b n)
    (hs : C b s) (he : C b e) :
    C b (fun i => (request g a rule (n i) (s i) (e i)).val) := by
  have k : C b (fun i => (query g a (e i)).test (n i)) :=
    d.meet (r := fun _ => g.Edge) cov (by intro δ b k v w _; exact d.edge) he.fst he.snd hn
  have ht : C b (fun i => target g a (n i) (e i)) := k.cond he.snd he.fst
  exact C.ofCode _ (C.findSeek (Covered.lists (cov.prod cov))
    (fun i q => test g a rule (s i).val q (e i).1 (target g a (n i) (e i)))
    (fun i => possible g a rule (n i) (s i) (e i))
    (testCode rule ok d cov ((hs.val.carry Nat).carry _) (C.arg (extra b Nat) (Table α))
      ((he.fst.carry Nat).carry _) ((ht.carry Nat).carry _) ((C.arg b Nat).carry _))).num

include ok in
theorem stagesCode (d : Development g) (cov : Covered a) (hn : C b n) :
    C b (fun i => stages g a rule (n i)) := by
  apply C.loop (stages g a rule) hn
  intro σ c j hj h
  have t := C.arg c ((α × α) × rule.State)
  exact ((cov.prod cov) hj).foldr
    (g := fun i e s => (request g a rule (j i) s e).val) h
    (requestCode rule ok d cov (hj.carry _) t.snd t.fst)

include ok in
theorem pickCode (d : Development g) (cov : Covered a) {x : δ → α} (hx : C b x) :
    C b (fun i => pick g a rule (x i)) := by
  have t := (stagesCode rule ok d cov (Development.index cov hx).succ).val
  have v := t.find? (g := fun i (e : α × α) => decide (e.1 = x i))
    ((C.arg b (α × α)).fst.eq (hx.carry _))
  exact (v.getD (hx.pair hx)).snd

def Directed (g : System α) (f : α → α) :=
  (∀ x, (g.next x = [] ∧ f x = x) ∨ g.Edge x (f x)) ∧
  ∀ x y, g.Meets g.Edge x y → ∃ i j, System.iterate f x i = System.iterate f y j

def Outcome (g : System α) (skip : α → Prop) (f : α → α) :=
  (∀ x, (g.next x = [] ∧ f x = x) ∨ g.Edge x (f x)) ∧
  (∀ x y, g.Red x y → ∃ n, g.Red y (System.iterate f x n)) ∧
  ∀ x y, g.Meets g.Edge x y →
    (∃ i j, System.iterate f x i = System.iterate f y j) ∨ skip x

include ok in
theorem runRule (d : Development g) (cov : Covered a) (onto : ∀ n, ∃ x : α, code x = n) :
    ∃ f, Rewriting.Total f ∧ Outcome g rule.skip f := by
  refine ⟨_,Rewriting.total onto (pickCode rule ok d cov (C.id α)),legal g a rule,
    fun _ _ => cofinal g a rule,?_⟩
  intro x y h
  refine (served g a rule h).imp_left ?_
  rintro ⟨_,_,u,v⟩
  obtain ⟨i,r⟩ := hits g a rule u
  obtain ⟨j,t⟩ := hits g a rule v
  exact ⟨i,j,r.trans t.symm⟩

/-- Without additional constraints an exception suffices just when the
usual safe-table extension cannot be established. -/
def plain (P : α → Prop) (probe : ∀ x, Probe (P x))
    (step : ∀ {p x y}, g.Valid p → g.Safe p → g.Meets g.Edge x y →
      (∃ q, Merge g p q x y) ∨ P x) : Rule g where
  good _ := True
  skip := P
  check _ := Probe.check True
  except := probe
  start := trivial
  extend := by
    intro p x y hp hs _ h
    obtain ⟨l,k,v,b,z⟩ := g.extend hp hs x
    rcases step v b h with ⟨q,m,u,w,r⟩|r
    · exact ⟨q,⟨k.trans m,u,w,g.persists m z⟩,trivial,.inl r⟩
    · exact ⟨l,⟨k,v,b,z⟩,trivial,.inr r⟩

variable (pairable : Pairable g)
include pairable in
theorem strategy (d : Development g) (cov : Covered a) (onto : ∀ n, ∃ x : α, code x = n) :
    ∃ f, Rewriting.Total f ∧ Directed g f := by
  let r := plain (g := g) (fun _ => False) (fun _ => Probe.check False)
    fun v b h => .inl (pairable v b h)
  have c : Checks r := ⟨fun _ _ => C.const _ true,fun _ _ => C.const _ false⟩
  obtain ⟨f,ef,leg,_,meet⟩ := runRule r c d cov onto
  exact ⟨f,ef,leg,fun x y h => (meet x y h).resolve_right id⟩

theorem simple (h : ∀ x, Simple g x) (d : Development g) (cov : Covered a)
    (onto : ∀ n, ∃ x : α, code x = n) : ∃ f, Rewriting.Total f ∧ Directed g f :=
  strategy (fun {_ x _} v s m => merge g v s (h x) m) d cov onto

end FrontierResearch.StrictSchedule
