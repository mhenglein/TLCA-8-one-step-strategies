import FrontierResearch.Beta

/-! Syntax with one label on each incoming link. Use a separate label for
a variable that is unchanged during a simultaneous substitution. -/
namespace FrontierResearch.Layers
open Beta

inductive LT (α : Type) where
  | var (q : α) (i : Nat)
  | lam (q : α) (b : LT α)
  | app (q : α) (f a : LT α)
deriving DecidableEq, Repr

namespace LT
variable {α β : Type}

def erase : LT α → Tm
  | .var _ i => .var i
  | .lam _ b => .lam b.erase
  | .app _ f a => .app f.erase a.erase

def root : LT α → α
  | .var q _ | .lam q _ | .app q _ _ => q

def fn (g : α → β) : LT α → LT β
  | .var q i => .var (g q) i
  | .lam q b => .lam (g q) (fn g b)
  | .app q f a => .app (g q) (fn g f) (fn g a)

def mark (q : α) : Tm → LT α
  | .var i => .var q i
  | .lam b => .lam q (mark q b)
  | .app f a => .app q (mark q f) (mark q a)

def bump (mix : α → α → α) (d : α) : LT α → LT α
  | .var q i => .var (mix d q) i
  | .lam q b => .lam (mix d q) b
  | .app q f a => .app (mix d q) f a

def under (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => ρ i + 1

def ren (ρ : Nat → Nat) : LT α → LT α
  | .var q i => .var q (ρ i)
  | .lam q b => .lam q (ren (under ρ) b)
  | .app q f a => .app q (ren ρ f) (ren ρ a)

/-- A substitution sends an index either to a new index with unchanged label
or to a term whose root receives that label. -/
abbrev Sub (α : Type) := Nat → Sum Nat (LT α)

def up (σ : Sub α) : Sub α
  | 0 => .inl 0
  | i+1 => match σ i with
    | .inl j => .inl (j+1)
    | .inr t => .inr (ren Nat.succ t)

def sub (mix : α → α → α) (σ : Sub α) : LT α → LT α
  | .var q i => match σ i with
    | .inl j => .var q j
    | .inr t => bump mix q t
  | .lam q b => .lam q (sub mix (up σ) b)
  | .app q f a => .app q (sub mix σ f) (sub mix σ a)

def top (a : LT α) : Sub α
  | 0 => .inr a
  | i+1 => .inl i

def contract (mix : α → α → α) (next : α → α) (d q : α) (b a : LT α) :=
  bump mix (mix d (next q)) (sub mix (top (bump mix (next q) a)) b)

end LT

/-- Natural budgets. A zero right budget blocks right firing, and a zero
left budget blocks left firing. In split terms every redex has at least one zero.
The extra time is only used to interpret a bounded number of rounds. -/
structure Mark where
  l : Nat
  r : Nat
  time : Nat
deriving DecidableEq, Repr

namespace Mark

def mix (p q : Mark) : Mark := ⟨min p.l q.l, min p.r q.r, max p.time q.time⟩

def next (q : Mark) : Mark := ⟨q.l - 1, q.r - 1, q.time+1⟩

def budget (c : Bool) (q : Mark) := if c then q.l else q.r

def active (c : Bool) (q : Mark) := 0 < q.budget c ∧ q.budget (!c) = 0

def allowed (n m : Nat) (q : Mark) :=
  (q.active true ∧ q.time < n) ∨ (q.active false ∧ q.time < m)

end Mark

abbrev Timed := LT Mark

inductive Fire (n m : Nat) : Timed → Timed → Prop where
  | root {d q : Mark} {b a : Timed} (h : q.allowed n m) :
      Fire n m (.app d (.lam q b) a) (LT.contract Mark.mix Mark.next d q b a)
  | lam {d b b'} : Fire n m b b' → Fire n m (.lam d b) (.lam d b')
  | left {d f f' a} : Fire n m f f' → Fire n m (.app d f a) (.app d f' a)
  | right {d f a a'} : Fire n m a a' → Fire n m (.app d f a) (.app d f a')

def Finished (n m : Nat) (t : Timed) := ∀ u, ¬ Fire n m t u

end FrontierResearch.Layers
