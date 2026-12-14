import FrontierResearch.LayersSyntax
import FrontierResearch.LayersGrid

/-! A two-sided interpretation. A size is shared, while a record on
either side sees only its own argument and the argument's size.
The left sort is true and the right sort is false. -/
namespace FrontierResearch.Layers

abbrev Amt (K : Nat) := Fin (K+1)
def cap (K i : Nat) : Amt K := ⟨min K i, by omega⟩

structure Side (K : Nat) (c : Bool) where
  D : Type
  blank : D
  raise : Mark → D → D
  abs : Mark → ((Amt K × D) → Amt K × D) → D
  fires : D → Bool
  call : D → (Amt K × D) → Amt K × D
  raiseBlank : ∀ q, raise q blank = blank
  inert : fires blank = false
  active : ∀ q f, fires (abs q f) = true → q.active c

variable {K : Nat} {A : Side K true} {B : Side K false}

structure Val (A : Side K true) (B : Side K false) where
  size : Amt K
  l : A.D
  r : B.D

namespace Val

def left (v : Val A B) := (v.size, v.l)
def right (v : Val A B) := (v.size, v.r)
def fromL (p : Amt K × A.D) : Val A B := ⟨p.1, p.2, B.blank⟩
def fromR (p : Amt K × B.D) : Val A B := ⟨p.1, A.blank, p.2⟩
def plain (i : Nat) : Val A B := ⟨cap K i, A.blank, B.blank⟩
def bump (q : Mark) (v : Val A B) : Val A B := ⟨v.size,A.raise q v.l,B.raise q v.r⟩

def lam (q : Mark) (h : Val A B → Val A B) : Val A B :=
  ⟨cap K ((h (plain 1)).size.val + 1),
    A.abs q (fun p => (h (fromL p)).left),
    B.abs q (fun p => (h (fromR p)).right)⟩

def app (q : Mark) (f v : Val A B) : Val A B :=
  bump q (if A.fires f.l then fromL (A.call f.l v.left)
          else if B.fires f.r then fromR (B.call f.r v.right)
          else plain (f.size.val + v.size.val + 1))

end Val

abbrev Env (A : Side K true) (B : Side K false) := Nat → Val A B
def push (ρ : Env A B) (v : Val A B) : Env A B
  | 0 => v
  | i+1 => ρ i

def eval (ρ : Env A B) : Timed → Val A B
  | .var q i => Val.bump q (ρ i)
  | .lam q b => Val.lam q (fun v => eval (push ρ v) b)
  | .app q f a => Val.app q (eval ρ f) (eval ρ a)

def observe (A : Side K true) (B : Side K false) (t : Timed) : Nat :=
  (eval (A := A) (B := B) (fun _ => Val.plain 1) t).size.val

/-- Existence of independent interpretations measuring the size after
any finished sequence using the indicated two cutoffs. -/
def Observation :=
  ∀ K : Nat, ∃ (L : Nat → Side K true) (R : Nat → Side K false),
    ∀ (n m : Nat) (t u : Timed), Cofinal.Path (Fire n m) t u → Finished n m u →
      observe (L n) (R m) t = min K (nodes u.erase)

/-- One uniform row bound for all assignments of initial marks on a
fixed tree. Its value need not be computable. -/
def Separation :=
  ∃ bound : Beta.Tm → Nat → Nat, ∀ (K : Nat) (L : Nat → Side K true)
    (R : Nat → Side K false) (t : Timed),
      ∃ key : Nat → Nat, (∀ i, key i < bound t.erase K) ∧
        ∀ i i', key i = key i' → ∀ j,
          observe (L i) (R j) t = observe (L i') (R j) t

end FrontierResearch.Layers
