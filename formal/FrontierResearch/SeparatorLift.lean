import FrontierResearch.SeparatorErase

/-! Lift a contraction across an erasure. The exception is exactly
the shape where erasure reveals a lambda in function position and
the next step uses that application. -/
namespace FrontierResearch.Separator
open Beta Tm Cofinal Strategy Protect Block Ends
open Diagonal (size)
open Tail (G)
variable {x y z u v a b s t : Tm}
local infixl:70 " ⬝ " => Tm.app

theorem liftErases (p : Path Erase x y) (F : Tm → Tm)
    (h : ∀ {u v}, Erase u v → Erase (F u) (F v)) :
    Path Erase (F x) (F y) := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (h e) ih

theorem shiftErase (h : Erase x y) : Erase (shift 1 x) (shift 1 y) := by
  have k (u) : subst (fun i => var (Nat.succ i)) u = shift 1 u := by
    rw [shift_eq,← sr var Nat.succ u,sid]
  have g := h.sub (fun i => var (Nat.succ i))
  rwa [k,k] at g

theorem substErases (u : Tm) {σ τ : Nat → Tm}
    (h : ∀ i, Path Erase (σ i) (τ i)) : Path Erase (subst σ u) (subst τ u) := by
  induction u generalizing σ τ with
  | var i => exact h i
  | app f b ih jh =>
    exact (liftErases (ih h) (· ⬝ subst σ b) Erase.left).trans
      (liftErases (jh h) (subst τ f ⬝ ·) Erase.right)
  | lam b ih =>
    have k (i) : Path Erase (up σ i) (up τ i) := by
      cases i with
      | zero => exact .nil _
      | succ i => exact liftErases (h i) (shift 1) shiftErase
    exact liftErases (ih k) lam Erase.body

theorem copiesErase (b : Tm) (h : Erase x y) : Path Erase (beta b x) (beta b y) := by
  apply substErases
  intro i
  cases i with
  | zero => exact .one h
  | succ i => exact .nil _

inductive Exposes : Tm → Tm → Tm → Prop where
  | root (b w a : Tm) :
      Exposes (hide (lam b) w ⬝ a) (lam b ⬝ a) (beta b a)
  | left {x y z a : Tm} : Exposes x y z → Exposes (x ⬝ a) (y ⬝ a) (z ⬝ a)
  | right {x y z a : Tm} : Exposes x y z → Exposes (a ⬝ x) (a ⬝ y) (a ⬝ z)
  | body {x y z : Tm} : Exposes x y z → Exposes (lam x) (lam y) (lam z)

def Lift (x z : Tm) := ∃ v, Step x v ∧ Path Erase v z

theorem Lift.under (p : Lift x z) (F : Tm → Tm)
    (e : ∀ {u v}, Step u v → Step (F u) (F v))
    (a : ∀ {u v}, Erase u v → Erase (F u) (F v)) : Lift (F x) (F z) := by
  obtain ⟨v,k,h⟩ := p
  exact ⟨_,e k,liftErases h _ a⟩

theorem transport (h : Erase x y) (e : Step y z) : Exposes x y z ∨ Lift x z := by
  induction h generalizing z with
  | root u w =>
    exact .inr ⟨hide z w,.appLeft (.lam (Enumeration.renamed e _)),.one (.root _ _)⟩
  | @body u v _ ih =>
    cases e with
    | lam g =>
      exact (ih g).imp Exposes.body (fun p => p.under lam Step.lam Erase.body)
  | @left u v a p ih =>
    cases e with
    | appLeft g =>
      exact (ih g).imp Exposes.left (fun q => q.under (· ⬝ a) Step.appLeft Erase.left)
    | appRight g => exact .inr ⟨_,.appRight g,.one (.left p)⟩
    | root =>
      cases p with
      | root => exact .inl (.root _ _ _)
      | body r => exact .inr ⟨_,.root _ _,.one (r.sub _)⟩
  | @right u v a p ih =>
    cases e with
    | appRight g =>
      exact (ih g).imp Exposes.right (fun q => q.under (a ⬝ ·) Step.appRight Erase.right)
    | appLeft g => exact .inr ⟨_,.appLeft g,.one (.right p)⟩
    | root => exact .inr ⟨_,.root _ _,copiesErase _ p⟩

end FrontierResearch.Separator
