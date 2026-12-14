import FrontierResearch.DelayFixed

/-! Infinitely many fixed points have a common weak head position even in a closed recurrent class with a nonrepeating weak head path. -/
namespace FrontierResearch.Delay
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b c f g t : Tm} {n m k i j : Nat}
open Clock (I)
open Diagonal (Closed ClosedAt size substClosed)
open Ray (stage chain shrink count)
open Root (Member)
open DirectedReturn
variable {l : List Tm}

def pair (i) := B i ⬝ B i

theorem turn (i y) : Path Head (B i ⬝ y) (y ⬝ B (i+1)) :=
  .cons (.left (headB i)) (.cons (.left (headC i)) (.one (swap (closedB _) _)))

theorem run (i) : Path Head (pair i) (pair (i+1)) :=
  (turn i _).trans (turn i _)

theorem start : Path Head (point 0) (pair 1) :=
  (drop (closedC _) (closedB _) 1).trans
    (.cons (.left (headC 0)) (.cons (swap (closedB _) _) (turn 0 _)))

theorem visit (i) : Path Head (point 0) (pair (i+1)) := by
  induction i with
  | zero => exact start
  | succ i ih => exact ih.trans (run _)

theorem big (i) : i ≤ size (B i) := by
  rw [B,size,size,count]
  omega

theorem drifts : Drifts (point 0) := by
  apply drift
  intro l
  obtain ⟨i,b⟩ := limit l
  refine ⟨_,visit i,fun e => ?_⟩
  have k := b _ e
  rw [pair,size] at k
  have := big (i+1)
  omega

/-- The witness f can be x itself, a closed periodic root redex.
The displayed family reaches it by weak head steps alone. -/
theorem predecessors :
    ∃ b a, Closed (lam b ⬝ a) ∧ Periodic (lam b ⬝ a) ∧ Drifts (lam b ⬝ a) ∧
      Infinite (lam b ⬝ a) ∧ ReturnHead.Many (lam b ⬝ a) := by
  have h : Closed (point 0) := ⟨closedLayers (closedC _) _,closedLayers (closedB _) _⟩
  exact ⟨var 0 ⬝ C 0,E (B 0),h,(member 0).2,drifts,infinite,many⟩

theorem pairExit (l) (k : Nat) : ∃ n, k ≤ n+1 ∧ Exit (point 0) l (pair (n+1)) := by
  obtain ⟨y,q,h⟩ := Context.exit (member 0).2.recurs drifts l
  obtain ⟨s,a,b⟩ := trail q
  obtain ⟨r,d⟩ := limit s
  let n := r+k
  by_cases u : Path Head y (pair (n+1))
  · exact ⟨n,by omega,h _ u⟩
  have v : pair (n+1) ∈ s ∨ Path Head y (pair (n+1)) := by
    apply (visit n).snocInd (motive := fun z => z ∈ s ∨ Path Head y z)
      (.inl a)
    rintro x z _ (m|m) e
    · exact (b _ m _ e).imp_right fun (j : x = y) => .one (j ▸ e)
    exact .inr (m.trans (.one e))
  have e := d _ (v.resolve_right u)
  rw [pair,size] at e
  have := big (n+1)
  omega

end FrontierResearch.Delay
