import FrontierResearch.LayersAlgebra

/-! A natural budget on each incoming link. The lambda link at a redex
must have strictly positive budget to contract. -/
namespace FrontierResearch.Layers

abbrev Credit := LT Nat
def positive (i : Nat) := decide (0 < i)
def greedy : Credit → Credit := LT.dev min Nat.pred positive
def inc (t : Credit) : Credit := t.fn Nat.succ
def clip (n : Nat) (t : Credit) : Credit := t.fn (min n)
def advance (t : Credit) : Credit := greedy (inc t)
def normal (t : Credit) := t.every (· = 0)
def depth (n : Nat) (t : Credit) := t.every (· ≤ n)

inductive Perm : Credit → Credit → Prop where
  | var (q i : Nat) : Perm (.var q i) (.var q i)
  | lam {d b b'} : Perm b b' → Perm (.lam d b) (.lam d b')
  | app {d f f' a a'} : Perm f f' → Perm a a' → Perm (.app d f a) (.app d f' a')
  | beta {d q b b' a a'} (p : 0 < q) : Perm b b' → Perm a a' →
      Perm (.app d (.lam q b) a) (LT.contract min Nat.pred d q b' a')

abbrev Perms := Cofinal.Path Perm

end FrontierResearch.Layers
