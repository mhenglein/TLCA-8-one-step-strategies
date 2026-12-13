import FrontierResearch.ChainCode

/-! Sufficient conditions for the three positive results. No lambda syntax
appears in the hypotheses. A fresh predecessor need not be computable. -/
namespace FrontierResearch.Rewriting
open Cofinal Chains Eff
variable {α : Type} [Numbered α]

def Total (f : α → α) :=
  ∃ F, Recursive.Unary F ∧ ∀ x, F (code x) = code (f x)

theorem total (onto : ∀ n, ∃ x : α, code x = n) {f : α → α} (h : C code f) : Total f := by
  let d n := Classical.choose (onto n)
  have eq (n) : code (d n) = n := Classical.choose_spec (onto n)
  have c := (h.num.reindex d).rebase ((C.input (fun n : Nat => n)).congr fun n => (eq n).symm)
  refine ⟨_,c.asUnary,fun x => ?_⟩
  rw [show d (code x) = x from Numbered.inj (eq _)]

variable [DecidableEq α]

/-- Projection for a development is enough. No supply of expansions needed. -/
theorem cofinal (s : System α) (u : Cover α) (onto : ∀ n, ∃ x : α, code x = n)
    (eff : Development s) (cov : Covered u) :
    ∃ f, Total f ∧ (∀ x, (s.next x = [] ∧ f x = x) ∨ s.Edge x (f x)) ∧
      ∀ x y, s.Red x y → ∃ n, s.Red y (System.iterate f x n) :=
  ⟨s.chooseStep u,total onto (eff.choose cov (C.id α)),s.legal u,fun _ _ => s.cofinal u⟩

structure Space (α : Type) [Numbered α] where
  next : α → List α
  vertices : Cover α
  onto : ∀ n, ∃ x : α, code x = n
  effective : C code next
  covered : Covered vertices

namespace Space
variable (s : Space α)
abbrev Step (x y : α) := y ∈ s.next x
abbrev Red := Path s.Step

def graph : Graph α where
  edge x y := s.Step x y ∨ s.Step y x
  symm := Or.symm
  rank := code
  inj := Numbered.inj

abbrev Conv := Path s.graph.edge
def Church := ∀ {x y}, s.Conv x y → ∃ z, s.Red x z ∧ s.Red y z

instance : DecidableRel s.graph.edge := fun x y =>
  inferInstanceAs (Decidable (y ∈ s.next x ∨ x ∈ s.next y))

/-- At every threshold there is an edge-preserving map to immediate
predecessors above that threshold. The map may identify vertices. -/
def Fresh := ∀ n, ∃ w : α → α,
  (∀ x, s.Step (w x) x ∧ n < code (w x)) ∧
    ∀ x y, s.graph.edge x y → s.graph.edge (w x) (w y)

omit [DecidableEq α] in
theorem room (h : s.Fresh) : s.graph.Room where
  neighbor x n := by
    obtain ⟨w,e,_⟩ := h n
    exact ⟨w x,.inr (e x).1,(e x).2⟩
  bridge x y n p := by
    obtain ⟨w,e,k⟩ := h n
    apply s.graph.prepend (.inr (e x).1) (e x).2
    induction p with
    | nil => exact .last (.inl (e _).1)
    | cons a _ ih => exact s.graph.prepend (k _ _ a) (e _).2 ih

theorem ranked : Ranked s.graph := by
  refine ⟨C.input code,?_⟩
  intro δ b x y hx hy
  refine ((hy.memL (s.effective.eval hx)).or (hx.memL (s.effective.eval hy))).truth ?_
  intro i
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  rfl

def Hits (f : α → α) (x y : α) := ∃ n, System.iterate f x n = y
def Enumerates (f : α → α) := ∀ x, ∃ t, s.Conv x t ∧ ∀ y, s.Conv x y → Hits f t y

theorem enumeration (h : s.Fresh) :
    ∃ f, Total f ∧ (∀ x, s.graph.edge x (f x)) ∧ s.Enumerates f :=
  ⟨_,total s.onto (s.ranked.successor (s.room h) s.covered (C.id α)),
    s.graph.edgeE s.vertices (s.room h),s.graph.enumerates s.vertices (s.room h)⟩

/-- Closed finite sets with certified return paths. -/
def Cert (c : α) (l : List α) :=
  c ∈ l ∧ ∀ v ∈ l, code c ≤ code v ∧ (∀ u ∈ s.next v, u ∈ l) ∧ s.Red v c

def Center (c : α) := ∃ l, s.Cert c l

def certTest (c : α) (l : List α) : Probe (s.Cert c l) :=
  (Probe.check (c ∈ l)).both (Probe.every
    (p := fun v => code c ≤ code v ∧ (∀ u ∈ s.next v, u ∈ l) ∧ s.Red v c) l fun v =>
      (Probe.check (code c ≤ code v)).both
        ((Probe.check (∀ u ∈ s.next v, u ∈ l)).both (paths s.vertices s.Step v c)))

def test (c : α) : Probe (s.Center c) :=
  Probe.someOf (p := s.Cert c) s.vertices.lists (s.certTest c)

def first (x : α) := (s.next x).find? fun y => (s.test y).test (code x)

def meeting (f : α → α) (x : α) := (s.first x).getD (f x)

theorem certProgram {δ : Type} {b n : δ → Nat} {x : δ → α} {l : δ → List α}
    (hx : C b x) (hl : C b l) (hn : C b n) :
    C b (fun i => (s.certTest (x i) (l i)).test (n i)) := by
  have t := C.arg b α
  have rel : Rel (extra b α) (fun _ => s.Step) := by
    intro τ d r u v _ hu hv
    exact hv.memL (s.effective.eval hu)
  have h := C.path (r := fun _ => s.Step) s.covered rel t (hx.carry _) (hn.carry _)
  have q := (s.effective.eval t).universal (p := fun (z : δ × α) w => w ∈ l z.1)
    ((C.arg _ α).memL ((hl.carry α).carry α))
  exact (hx.memL hl).and (hl.all (g := fun i v => decide (code (x i) ≤ code v) &&
    (decide (∀ w ∈ s.next v, w ∈ l i) && (paths s.vertices s.Step v (x i)).test (n i)))
    (((hx.num.carry α).le t.num).and (q.and h)))

theorem program {f : α → α} (hf : C code f) : C code (s.meeting f) := by
  have t := C.arg (code : α → Nat) α
  have n := (C.input (code : α → Nat)).carry α
  have v := (Covered.lists s.covered n).any (g := fun (z : α × α) l =>
    (s.certTest z.2 l).test (code z.1)) (s.certProgram (t.carry _) (C.arg _ _) (n.carry _))
  exact (s.effective.find? (g := fun x y => (s.test y).test (code x)) v).getD hf

end Space
end FrontierResearch.Rewriting
