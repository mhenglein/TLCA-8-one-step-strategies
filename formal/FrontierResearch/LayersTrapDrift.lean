import FrontierResearch.LayersTrapCatch

/-! Starting at U B or U U, the right component keeps its original
base under weak head reduction. The two trajectories are disjoint. -/
namespace FrontierResearch.LayersTrap
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Diagonal (size ClosedAt Closed)
open Tail (G)
open Ray (stage develops)
open Delay (E layers closedE closedLayers layerBound swap)
open Root (Member)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v t s : Tm} {i j n : Nat}

def tower : Nat → Tm → Tm
  | 0, x => x
  | n+1, x => D (tower n x)

theorem turn (n) : Path Head (U ⬝ tower n B) (U ⬝ tower (n+1) B) := by
  refine .cons (headU _) ?_
  cases n with
  | zero => exact .one (.left headB)
  | succ n => exact .cons (.left (headD _)) (.one (.left headB))

theorem visit (n) : Path Head (point 0) (U ⬝ tower n B) := by
  induction n with
  | zero => exact Delay.drop closedU closedB 1
  | succ n ih => exact ih.trans (turn n)

theorem drifts : Drifts (point 0) := by
  apply drift
  intro l
  obtain ⟨n,g⟩ := limit l
  have big : n ≤ size (tower n B) := by
    clear g
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => rw [tower,D,size,size]; omega
  refine ⟨_,visit n,fun i => ?_⟩
  have a := g _ i
  rw [size] at a
  omega

theorem allDrift (a : Same G (point 0) t) : Drifts t :=
  (transport (reaches G (member 0).2.recurs (sym G a)) drifts).1

inductive On (a : Tm) : Tm → Prop where
  | turn (n : Nat) : On a (U ⬝ tower n a)
  | copy (n : Nat) : On a (tower n a ⬝ tower (n+1) a)
  | reset (n : Nat) : On a (B ⬝ tower (n+1) a)

theorem On.step (p : On x y) (b : x = B ∨ x = U) (h : Head y t) : On x t := by
  cases p with
  | turn n =>
    rw [h.unique (headU _)]
    exact .copy n
  | copy n =>
    cases n with
    | zero =>
      rcases b with rfl|rfl
      · rw [h.unique (.left headB)]
        exact .turn 1
      rw [h.unique (headU _)]
      exact .copy 1
    | succ n =>
      rw [h.unique (.left (headD _))]
      exact .reset (n+1)
  | reset n =>
    rw [h.unique (.left headB)]
    exact .turn (n+1)

theorem rightBase (b : x = B ∨ x = U) (r : Path Head (U ⬝ x) t) :
    ∃ u n, t = u ⬝ tower n x := by
  have p := r.snocInd (motive := On x) (.turn 0) fun _ _ _ a e => a.step b e
  cases p with
  | turn n => exact ⟨_,n,rfl⟩
  | copy n => exact ⟨_,n+1,rfl⟩
  | reset n => exact ⟨_,n+1,rfl⟩

theorem different (i j) : tower i B ≠ tower j U := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact fun e => nomatch e
    | succ => exact fun e => nomatch e
  | succ i ih =>
    cases j with
    | zero => exact fun e => nomatch e
    | succ j =>
      intro e
      exact ih j (Tm.app.inj (Tm.app.inj e).1).2

theorem noSingleton (t) : ¬ Traps (point 0) [t] := by
  intro h
  have pair (y) (p : Stack y) : Path Head (U ⬝ y) t := by
    obtain ⟨v,m,a⟩ := h _ (both .base p) _ (.nil _)
    rwa [List.mem_singleton.mp m] at a
  obtain ⟨u,i,e⟩ := rightBase (.inl rfl) (pair B .base)
  obtain ⟨v,j,f⟩ := rightBase (.inr rfl) (pair U .turn)
  exact different i j (Tm.app.inj (e.symm.trans f)).2

/-- An infinite periodic class with a minimal two-term trap and drift.
The finite layers still pass at every radius and every periodic centre. -/
theorem exampleClass :
    Closed (point 0) ∧ Marker.Rooted (point 0) ∧ star (point 0) = point 0 ∧
    Infinite (point 0) ∧ (∀ t, Same G (point 0) t → Drifts t) ∧
    Traps (point 0) cut ∧ (∀ t, ¬ Traps (point 0) [t]) ∧ EscapeAt (point 0) ∧
    ∀ x k, Same G (point 0) x → Period x k → ∀ n, ∃ b, ∀ h, b ≤ h →
      Sphere.check x k n h = true :=
  ⟨⟨closedE closedU,closedE closedB⟩,⟨_,_,rfl⟩,fixed _,infinite,fun _ => allDrift,
    traps,noSingleton,escape,fun _ _ => accepts⟩

end FrontierResearch.LayersTrap
