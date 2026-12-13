import FrontierResearch.CoverCode

/-! Search over finite walks. All path tests operate on the lists they
actually receive, including unsuccessful candidates. -/
namespace FrontierResearch.Eff
open Cofinal
variable {σ α β : Type} [Numbered α] [Numbered β] {a : σ → Nat}

def Rel (a : σ → Nat) (r : σ → α → α → Prop) [∀ i, DecidableRel (r i)] :=
  ∀ {δ : Type} {b : δ → Nat} (k : δ → σ) {x y : δ → α}, C b (fun i => a (k i)) →
    C b x → C b y → C b (fun i => decide (r (k i) (x i) (y i)))

namespace C
variable [DecidableEq α]
variable {r : σ → α → α → Prop} [∀ i, DecidableRel (r i)] {x y z : σ → α}

private def scan (r : α → α → Prop) [DecidableRel r] (z x : α) (s : Option α × Bool) :=
  (Option.some x, if s.1.isSome then decide (r x (s.1.getD z)) && s.2 else decide (x = z))

omit [Numbered α] in
private theorem scan_eq (r : α → α → Prop) [DecidableRel r] (z x : α) (l : List α) :
    (x :: l).foldr (scan r z) (none,true) =
      (Option.some x, @decide _ (walkDec r z x l)) := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih =>
    rw [List.foldr_cons, ih]
    refine Prod.ext rfl ?_
    apply Bool.eq_iff_iff.mpr
    simp [scan]
    rfl


theorem walk {l : σ → List α} (hr : Rel a r) (hx : C a x) (hz : C a z) (hl : C a l) :
    C a (fun i => @decide _ (walkDec (r i) (z i) (x i) (l i))) := by
  let T := α × Option α × Bool
  have w := arg a T
  have z' := hz.carry T
  have e := hr Prod.fst left w.fst (w.snd.fst.getD z')
  have h := (hx.cons hl).foldr (g := fun i => scan (r i) (z i))
    (const _ ((none : Option α),true))
    (w.fst.some.pair (w.snd.fst.isSome.cond (e.and w.snd.snd) (w.fst.eq z')))
  exact h.snd.congr fun i => by rw [scan_eq]

theorem path {u : Cover α} (cov : Covered u) (hr : Rel a r)
    (hx : C a x) (hy : C a y) {n : σ → Nat} (hn : C a n) :
    C a (fun i => (paths u (r i) (x i) (y i)).test (n i)) := by
  apply (cov.lists hn).any (g := fun i l => @decide _ (walkDec (r i) (y i) (x i) l))
  refine walk (r := fun z : σ × List α => r z.1) ?_ (hx.carry _) (hy.carry _) (arg a _)
  intro δ b k s t h
  exact hr (fun j => (k j).1) (left.rebase h)

theorem fixed {p : σ → Table α} (hp : C a p) (hx : C a x) (hy : C a y) :
    C a (fun i => decide (Fixed (p i) (x i) (y i))) :=
  (hp.any (g := fun i (e : α × α) => decide (x i = e.1) && decide (y i = e.2))
    (((hx.carry _).eq (arg a (α × α)).fst).and ((hy.carry _).eq (arg a (α × α)).snd))).truth
    fun i => by simp [Fixed, Prod.exists]

theorem fixedRel {p : σ → Table α} (hp : C a p) :
    Rel a (fun i => Fixed (p i)) := by
  intro δ b k s t h
  exact fixed (hp.onArgs (r := k) h)

theorem route {u : Cover α} (cov : Covered u) {p : σ → Table α} (hp : C a p)
    (hx : C a x) (hy : C a y) {n : σ → Nat} (hn : C a n) :
    C a (fun i => (paths u (Fixed (p i)) (x i) (y i)).test (n i)) :=
  path cov hp.fixedRel hx hy hn

end C
end FrontierResearch.Eff
