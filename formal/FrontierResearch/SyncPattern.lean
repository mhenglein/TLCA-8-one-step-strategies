import FrontierResearch.ContextControls
import FrontierResearch.RotorTerm

/-! A test term may contain applied free variables. In a filling they can create extra redexes before an erasing step. Ignore the entire application, while retaining the test at every other position. -/
namespace FrontierResearch.Sync
open Beta Tm Strategy Cofinal Protect Block Ends
open Tail (G)
open Ray (stage)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j : Nat} {l : List Tm}

variable {σ τ : Nat → Tm}

/-- A variable above the surrounding binders, used as a function. -/
inductive Blocked (k : Nat) : Tm → Prop where
  | first {i : Nat} {a : Tm} : k ≤ i → Blocked k (var i ⬝ a)
  | next {f a : Tm} : Blocked k f → Blocked k (f ⬝ a)

theorem Blocked.change (p : Blocked k x)
    (h : ∀ i, k ≤ i → ∃ j, m ≤ j ∧ σ i = var j) :
    Blocked m (subst σ x) := by
  induction p with
  | first e =>
    obtain ⟨_,q,r⟩ := h _ e
    rw [subst,subst,r]
    exact .first q
  | next _ ih => exact .next ih

theorem Blocked.rename (p : Blocked k x) {r : Nat → Nat}
    (h : ∀ i, k ≤ i → m ≤ r i) : Blocked m (ren r x) := by
  induction p with
  | first e => exact .first (h _ e)
  | next _ ih => exact .next ih

theorem Blocked.notLam (p : Blocked k x) (b) : x ≠ lam b := by
  intro e
  cases e
  cases p

theorem other (h : ∀ b, f ≠ lam b) (a) : star (f ⬝ a) = star f ⬝ star a := by
  cases f with
  | lam b => exact (h b rfl).elim
  | _ => rfl

theorem Blocked.starred (p : Blocked k x) : Blocked k (star x) := by
  induction p with
  | first e => exact .first e
  | next h ih => rw [other h.notLam]; exact .next ih

/-- Compare a test term with a filled term. The only unrestricted
positions are applications headed by a free variable of the test. -/
inductive Match : Nat → (Nat → Tm) → Tm → Tm → Prop where
  | var {k i : Nat} {σ : Nat → Tm} : Match k σ (.var i) (σ i)
  | lam {k : Nat} {σ : Nat → Tm} {b c : Tm} : Match (k+1) (up σ) b c → Match k σ (.lam b) (.lam c)
  | app {k : Nat} {σ : Nat → Tm} {f g a b : Tm} : Match k σ f g → Match k σ a b → Match k σ (.app f a) (.app g b)
  | hide {k : Nat} {σ : Nat → Tm} {x y : Tm} : Blocked k x → Match k σ x y

theorem Match.fill (x k σ) : Match k σ x (subst σ x) := by
  induction x generalizing k σ with
  | var => exact .var
  | app _ _ ih jh => exact .app (ih _ _) (jh _ _)
  | lam _ ih => exact .lam (ih _ _)

theorem Match.rename (p : Match k σ x y) (r : Nat → Nat)
    (h : ∀ i, k ≤ i → m ≤ r i) (g : ∀ i, ren r (σ i) = τ (r i)) :
    Match m τ (ren r x) (ren r y) := by
  induction p generalizing m τ r with
  | var => rw [g]; exact .var
  | app _ _ ih jh => exact .app (ih r h g) (jh r h g)
  | hide b => exact .hide (b.rename h)
  | lam _ ih =>
    refine .lam (ih (under r) ?_ ?_)
    · intro i a
      cases i with
      | zero => omega
      | succ => exact Nat.succ_le_succ (h _ (Nat.le_of_succ_le_succ a))
    · intro i
      cases i with
      | zero => rfl
      | succ i =>
        rw [up,shift_eq,rr]
        change ren (fun j => Nat.succ (r j)) _ = shift 1 (τ (r i))
        rw [← g,shift_eq,rr]

theorem Match.lift (p : Match k σ x y) :
    Match (k+1) (up σ) (shift 1 x) (shift 1 y) := by
  rw [shift_eq,shift_eq]
  exact p.rename Nat.succ (fun _ => Nat.succ_le_succ) (fun i => (shift_eq (σ i)).symm)

end FrontierResearch.Sync
