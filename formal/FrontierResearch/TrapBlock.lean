import FrontierResearch.TrapResidual

/-! If a short reduction of the left target is accessible, the triangle gives access to an iterate of the right target. The periodic orbit then returns without meeting the deletion. -/
namespace FrontierResearch.Trap
open Beta Tm Cofinal Strategy Protect Block Ends Count Context Passage
open Diagonal (size ClosedAt Closed)
open Tail (G)
open Ray (stage develops targets)
open Marker
variable {l : List Tm} {F J : Tm → Tm} {r h : Nat} {s : Tm}
open Seal (fill put binder unchanged)
open Root (Member)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b f g t : Tm} {k i j n m o : Nat}

def Target (l : List Tm) (x : Tm) (n : Nat) (y : Tm) :=
  Member x y ∧ ClearCycle (l.flatMap targets) y ∧ ClearCycle (spread l n) y

theorem short (e : Trouble l (Target l x) k F J n s u v)
    (d : Along r F J) (a : Span m (F v) y) (b : r+m ≤ n) (p : Avoid l s y) : False := by
  obtain ⟨h,q,g⟩ := e.test _ b
  have w := (Sync.turn a).trans (Sync.shift (d v) m)
  have r := w.safe (Nat.le_refl _) (g m)
  exact e.remote.missed ((p.trans r).trans (cycleBack h.2 q m))

theorem reject (e : Bad l (Target l x) k F J)
    (d : Along r F J) {K} (a : Trail F K m) (b : Bypass K) : False := by
  obtain ⟨i,t⟩ := limit l
  obtain ⟨s,u,v,h⟩ := e (i+(r+m))
  have q := (a u).2.avoid (l := l) (fun z j => by have := t z j; have := h.large; omega)
  have f := (b.path h.large h.far h.reduce).avoid (l := l) (fun z j => by have := t z j; omega)
  exact short h d (a v).1 (Nat.le_add_left _ _) (h.enter.trans (q.trans f))

theorem retain (e : Bad l (Target l x) k F J)
    (d : Along r F J) {K} (a : Trail F K m) (g : Result o y K) : One o y K := by
  cases g with
  | one p => exact p
  | more b => exact (reject e d a b).elim
  | none c =>
    obtain ⟨i,t⟩ := limit l
    obtain ⟨s,u,v,h⟩ := e (i+(r+m))
    have q := (a u).2.avoid (l := l) (fun z j => by have := t z j; have := h.large; omega)
    exact (short h d (a v).1 (Nat.le_add_left _ _) (h.enter.trans q)).elim

theorem small (e : Bad l (Target l x) k F J)
    (d : Along r F J) {K} (a : Trail F K m) (p : One o y K)
    (t : ∀ z ∈ l, size z < i) : size y < i := by
  apply Nat.lt_of_not_ge
  intro b
  obtain ⟨s,u,v,h⟩ := e (i+(r+m))
  have q := (a u).2.avoid (l := l) (fun z j => by have := t z j; have := h.large; omega)
  have g := (through p h.reduce).avoid (l := l) (fun z j => Nat.lt_of_lt_of_le (t z j) b)
  exact short h d (a v).1 (Nat.le_add_left _ _) (h.enter.trans (q.trans g))

end FrontierResearch.Trap
