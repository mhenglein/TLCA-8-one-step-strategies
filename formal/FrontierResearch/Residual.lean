import FrontierResearch.Beta

/-! Mark a family of redex occurrences. A contraction removes its own
mark and transfers marks on the body and argument by substitution. -/
namespace FrontierResearch.Residual
open Beta

inductive Term where
  | v (n : Nat)
  | l (b : Term)
  | a (marked : Bool) (f x : Term)
  deriving DecidableEq

open Term

def erase : Term → Tm
  | v n => .var n
  | l b => .lam (erase b)
  | a _ f x => .app (erase f) (erase x)

def lift (k : Nat) : Term → Term
  | v n => if k ≤ n then v (n+1) else v n
  | l b => l (lift (k+1) b)
  | a m f x => a m (lift k f) (lift k x)

def up (σ : Nat → Term) : Nat → Term
  | 0 => v 0
  | n+1 => lift 0 (σ n)

def sub (σ : Nat → Term) : Term → Term
  | v n => σ n
  | l b => l (sub (up σ) b)
  | a m f x => a m (sub σ f) (sub σ x)

def plug (b x : Term) := sub (fun | 0 => x | n+1 => v n) b

inductive Contract : Term → Term → Prop where
  | root {m b x} : Contract (a m (l b) x) (plug b x)
  | left {m f g x} : Contract f g → Contract (a m f x) (a m g x)
  | right {m f x y} : Contract x y → Contract (a m f x) (a m f y)
  | body {b c} : Contract b c → Contract (l b) (l c)

theorem eraseLift (k : Nat) (t : Term) :
    erase (lift k t) = Tm.shiftAt 1 k (erase t) := by
  induction t generalizing k with
  | v n => simp [lift,erase,Tm.shiftAt]; split <;> rfl
  | l _ ih => simp [lift,erase,Tm.shiftAt,ih]
  | a _ _ _ ih jh => simp [lift,erase,Tm.shiftAt,ih,jh]

theorem eraseSub (σ : Nat → Term) (t : Term) :
    erase (sub σ t) = Tm.subst (fun n => erase (σ n)) (erase t) := by
  induction t generalizing σ with
  | v => rfl
  | a _ _ _ ih jh => simp [sub,erase,Tm.subst,ih,jh]
  | l _ ih =>
    simp only [sub,erase,Tm.subst,ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ => exact eraseLift 0 _

theorem underlying {t u} (h : Contract t u) : Step (erase t) (erase u) := by
  induction h with
  | left _ ih => exact .appLeft ih
  | right _ ih => exact .appRight ih
  | body _ ih => exact .lam ih
  | @root m b x =>
    have eq : erase (plug b x) = Tm.beta (erase b) (erase x) := by
      rw [plug,eraseSub,Tm.beta]
      congr 1
      funext i
      cases i <;> rfl
    rw [eq]
    exact .root _ _

/-- The sole mark starts inside F. The first step copies it disjointly.
After the next step the argument copy lies inside the other redex. -/
def F := l (a true (l (v 0)) (v 0))
def dup := l (a false (v 0) (a false (v 0) (v 1)))
def arg := a false F (v 0)

theorem nesting :
    Contract (a false dup F) (a false F arg) ∧
    Contract (a false F arg) (a true (l (v 0)) arg) :=
  ⟨.root,.root⟩

theorem erasure : Contract (a false (l (v 1)) F) (v 0) := .root

theorem capture : Contract (a false (l (l (v 1))) (v 0)) (l (v 1)) := .root

def delta := l (a false (v 0) (v 0))
def loop := a true delta delta

theorem selfStep : Contract loop (a false delta delta) ∧ Step (erase loop) (erase loop) :=
  ⟨.root, underlying (u := a false delta delta) .root⟩

end FrontierResearch.Residual
