import FrontierResearch.Diagonal

/-! Bracket abstraction over closed terms. Variables in expressions are
parameters of the compiler. They are distinct from de Bruijn indices. -/
namespace FrontierResearch.Recursive
open Beta Tm Diagonal

abbrev Value := { t : Tm // Closed t }
def num (n : Nat) : Value := ⟨numeral n,closedNumeral n⟩
def applyV (f x : Value) : Value := ⟨app f.val x.val,f.property,x.property⟩
infixl:75 " ·ₜ " => applyV

def Red (x y : Value) := Multi x.val y.val
infix:50 " ⟶* " => Red

theorem Red.refl (x : Value) : x ⟶* x := Multi.refl _
theorem Red.trans {x y z : Value} (u : x ⟶* y) (v : y ⟶* z) : x ⟶* z :=
  Strategy.trans u v
theorem Red.app {x y a b : Value} (u : x ⟶* y) (v : a ⟶* b) : x ·ₜ a ⟶* y ·ₜ b :=
  Multi.app u v

private theorem shiftClosed (x : Value) : shift 1 x.val = x.val := by
  rw [shift_eq,← sid (ren Nat.succ x.val),sr]
  exact substClosed x.property _ (by intros; omega)

private theorem subClosed (x : Value) (σ) : subst σ x.val = x.val :=
  substClosed x.property _ (by intros; omega)

def idV : Value := ⟨lam (var 0),by simp [Closed,ClosedAt]⟩
def constV : Value := ⟨lam (lam (var 1)),by simp [Closed,ClosedAt]⟩
def distV : Value :=
  ⟨lam (lam (lam (app (app (var 2) (var 0)) (app (var 1) (var 0))))),
    by simp [Closed,ClosedAt]⟩

private theorem idRun (x : Value) : idV ·ₜ x ⟶* x :=
  Multi.tail (.refl _) (Step.root (var 0) x.val)

private theorem constRun (x y : Value) : constV ·ₜ x ·ₜ y ⟶* x := by
  have e : beta (lam (var 1)) x.val = lam x.val := by
    simp only [beta,subst,up,betaSub,shiftClosed]
  have h : Step (app constV.val x.val) (lam x.val) := e ▸ Step.root _ _
  exact Multi.tail (.tail (.refl _) (.appLeft h)) (discard x.property _)

private theorem distRun (f g x : Value) :
    distV ·ₜ f ·ₜ g ·ₜ x ⟶* f ·ₜ x ·ₜ (g ·ₜ x) := by
  let b := app (app (var 2) (var 0)) (app (var 1) (var 0))
  have e : beta (subst (up (betaSub g.val)) (subst (up (up (betaSub f.val))) b)) x.val = (f ·ₜ x ·ₜ (g ·ₜ x)).val := by
    simp only [b,beta,subst,up,betaSub,shiftClosed,show shift 1 (var 0) = var 1 from rfl,subClosed,applyV]
  have r : Multi (distV ·ₜ f ·ₜ g ·ₜ x).val (beta (subst (up (betaSub g.val)) (subst (up (up (betaSub f.val))) b)) x.val) := by
    exact .tail (.tail (.tail (.refl _) (.appLeft (.appLeft (.root _ _))))
      (.appLeft (.root _ _))) (.root _ _)
  rw [e] at r; exact r

inductive Expr (α : Type) where
  | param : α → Expr α
  | lit : Value → Expr α
  | ap : Expr α → Expr α → Expr α

namespace Expr
variable {α : Type}
infixl:75 " ·ₑ " => ap

def eval (ρ : α → Value) : Expr α → Value
  | param a => ρ a
  | lit v => v
  | ap f x => eval ρ f ·ₜ eval ρ x

def add (x : Value) (ρ : α → Value) : Option α → Value
  | none => x
  | some a => ρ a

/-- The newest variable is represented by none. -/
def abstract1 : Expr (Option α) → Expr α
  | param none => lit idV
  | param (some a) => lit constV ·ₑ param a
  | lit t => lit constV ·ₑ lit t
  | ap f a => lit distV ·ₑ abstract1 f ·ₑ abstract1 a

theorem abstractRun (ρ : α → Value) (b : Expr (Option α)) (x : Value) :
    eval ρ (abstract1 b) ·ₜ x ⟶* eval (add x ρ) b := by
  induction b with
  | param a => cases a with
    | none => exact idRun x
    | some a => exact constRun (ρ a) x
  | lit t => exact constRun t x
  | ap f a l r => exact (distRun (eval ρ (abstract1 f)) (eval ρ (abstract1 a)) x).trans (l.app r)

abbrev Body (α : Type) := Expr (Option (Option α))

def lift : Expr α → Body α
  | param a => param (some (some a))
  | lit v => lit v
  | ap f x => lift f ·ₑ lift x

def arg : Body α := param none
def self : Body α := param (some none) ·ₑ param (some none)

theorem liftEval (ρ : α → Value) (f x : Value) (a : Expr α) :
    eval (add x (add f ρ)) (lift a) = eval ρ a := by
  induction a with
  | param | lit => rfl
  | ap _ _ ih jh => simp only [eval,lift,ih,jh]

/-- Apply a double abstraction to itself to expose a recursive call. -/
def loop (b : Body α) (x : Expr α) : Expr α :=
  let d := abstract1 (abstract1 b)
  d ·ₑ d ·ₑ x

def driver (ρ : α → Value) (b : Body α) := eval ρ (abstract1 (abstract1 b))

theorem unfoldLoop (ρ : α → Value) (b : Body α) (x : Value) :
    driver ρ b ·ₜ driver ρ b ·ₜ x ⟶* eval (add x (add (driver ρ b) ρ)) b :=
  ((abstractRun ρ (abstract1 b) (driver ρ b)).app (.refl x)).trans (abstractRun _ b x)

end Expr
end FrontierResearch.Recursive
