import FrontierResearch.PassSub

/-! Follow a weak head step past a sweep. Between visits to a bare argument, protection of that argument persists. -/
namespace FrontierResearch.Passage
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b c f g t : Tm} {n m k i j o : Nat}
open Diagonal
variable {S T : Nat → Prop} {σ τ : Nat → Tm}

/-- The selected weak head redex takes the bare free index o. -/
inductive Visit (o : Nat) : Tm → Prop where
  | root (b : Tm) : Visit o (lam b ⬝ var o)
  | left {f a : Tm} : Visit o f → Visit o (f ⬝ a)

theorem Visit.next (p : Visit o x) : ∃ u, Head x u := by
  induction p with
  | root => exact ⟨_,.root _ _⟩
  | left _ ih =>
    obtain ⟨_,r⟩ := ih
    exact ⟨_,.left r⟩

theorem Visit.openTerm (p : Visit o x) : ¬ ClosedAt o x := by
  induction p with
  | root => exact fun h => Nat.lt_irrefl _ h.2
  | left _ ih => exact fun h => ih h.1

def Watch (o i : Nat) := i = o

theorem Sweep.fireAt {h : Prop} (p : Sweep (add h S) b c) (q : Sweep S a t)
    (e : ∀ i, a = Tm.var i → S i → h) : Sweep S (beta b a) (beta c t) := by
  apply p.sub (σ := betaSub a) (τ := betaSub t)
  · intro i j w g
    cases i with
    | zero => exact e j w g
    | succ =>
      cases Tm.var.inj w
      exact g
  · intro i
    cases i with
    | zero => exact q
    | succ => exact .var _

theorem project (r : Head x u) (p : Sweep S x y)
    (k : S o → ¬ Visit o x) (c : ∀ i, S i → i = o) :
    ∃ v, Path Head y v ∧ Sweep S u v := by
  induction r generalizing y with
  | root =>
    cases p with
    | app f a =>
      cases f with
      | lam b =>
        refine ⟨_,.one (.root _ _),b.fireAt a ?_⟩
        intro i h e
        cases c i e
        subst_vars
        exact k e (.root _)
    | fire _ b a => exact ⟨_,.nil _,b.fireAt a (fun _ _ _ => True.intro)⟩
  | left e ih =>
    cases p with
    | fire => cases e
    | app f a =>
      obtain ⟨_,t,g⟩ := ih f fun h r => k h (.left r)
      refine ⟨_,?_,.app g a⟩
      clear f k
      induction t with
      | nil => exact .nil _
      | cons e _ j => exact .cons (.left e) (j g)

theorem projectPath (r : Path Head x u) (p : Sweep Free x y) :
    ∃ v, Path Head y v ∧ Sweep Free u v := by
  induction r generalizing y with
  | nil => exact ⟨_,.nil _,p⟩
  | cons e _ ih =>
    obtain ⟨_,h,b⟩ := project (o := 0) e p (fun z => False.elim z) (fun _ z => False.elim z)
    obtain ⟨_,i,g⟩ := ih b
    exact ⟨_,h.trans i,g⟩

end FrontierResearch.Passage
