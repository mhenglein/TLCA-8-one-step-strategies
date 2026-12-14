import FrontierResearch.ContextUniform

/-! Descend through the internal suffix. At an application change the two sides in a safe order or pass to a single child. Once the surrounding frame is large enough every step inside it is safe. -/
namespace FrontierResearch.Context
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open LiftHead (Walk)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j o : Nat} {l : List Tm}

variable {F J : Tm → Tm}

variable {h r : Nat} {P : Nat → Tm → Prop} {s : Tm}

def Good (l : List Tm) (P : Nat → Tm → Prop) (h : Nat) :=
  ∀ o k F J r, Frame o h k F → Frame o h k J → Along r F J → ¬ Bad l P k F J

theorem deeper (a : ∀ z ∈ l, size z < h) : Good l P h := by
  intro o k F J r c _ p e
  obtain ⟨s,u,v,w⟩ := e r
  exact (w.remote _ _ (Nat.zero_le _) (.nil _)).2 r _ (Nat.le_refl _) (p v)
    (w.enter.trans ((c.deep w.reduce).avoid a))

theorem application (e : Trouble l P k F J n s (x ⬝ a) (y ⬝ b))
    (c : Frame o h k F) (p : Along r F J) (q : r ≤ n)
    (v : G.Red x y) (w : G.Red a b) (t : ∀ z ∈ l, size z < i)
    (L : ∀ a b, ClosedAt k a → G.Red a b → size a ≤ i → size b ≤ i →
      FreeFrom l P k (fun z => F (z ⬝ a)) (fun z => J (z ⬝ b)) m)
    (R : ∀ x y, ClosedAt k x → G.Red x y → size x ≤ i → size y ≤ i →
      FreeFrom l P k (fun z => F (x ⬝ z)) (fun z => J (y ⬝ z)) j)
    (N : m+j+2*i+2 ≤ n) : False := by
  have g := e.large
  have f := e.far
  rw [size] at g f
  by_cases z : i ≤ size x ∧ i ≤ size b
  · exact e.blocked c p t q ((byLeft w z.1).trans (byRight v z.2))
  by_cases u : i ≤ size a ∧ i ≤ size y
  · exact e.blocked c p t q ((byRight v u.1).trans (byLeft w u.2))
  by_cases X : i ≤ size x
  · have h := e.less (m := m) (by omega)
    exact L a b e.scope.2 w (by omega) (by omega) s x y
      ⟨e.scope.1,by omega,by omega,v,h.enter,h.tall,h.remote,h.test⟩
  have h := e.less (m := j) (by omega)
  exact R x y e.scope.1 v (by omega) (by omega) s a b
    ⟨e.scope.2,by omega,by omega,w,h.enter,h.tall,h.remote,h.test⟩

theorem shallower (test : Forces l P) (e : Good l P (h+1)) : Good l P h := by
  intro o k F J r c g p bad
  obtain ⟨i,t⟩ := limit l
  obtain ⟨m,L⟩ := uniform (l := l) (P := P) (k := k)
    (fun a z => F (z ⬝ a)) (fun b z => J (z ⬝ b)) i fun _ _ z w => by
      obtain ⟨_,q⟩ := span w
      exact e _ _ _ _ _ (c.left z) (g.left (Seal.within z w)) (p.left c q)
  obtain ⟨j,R⟩ := uniform (l := l) (P := P) (k := k)
    (fun a z => F (a ⬝ z)) (fun b z => J (b ⬝ z)) i fun _ _ z w => by
      obtain ⟨_,q⟩ := span w
      exact e _ _ _ _ _ (c.right z) (g.right (Seal.within z w)) (p.right c q)
  obtain ⟨a,A⟩ := free (e _ _ _ _ _ c.lam g.lam p.lam)
  let n := a+r+m+j+2*i+2
  obtain ⟨s,u,v,o,y⟩ := bad.inside c g p test n
  cases u with
  | var => have := o.large; rw [size] at this; unfold n at this; omega
  | lam x =>
    obtain ⟨b,rfl,w⟩ := insideLam y
    have l := o.large
    have j := o.far
    rw [size] at l j
    have f := o.less (m := a) (by unfold n; omega)
    unfold n at l j
    exact A s x b ⟨o.scope,by omega,by omega,w,f.enter,f.tall,f.remote,f.test⟩
  | app =>
    obtain ⟨_,_,rfl,r₁,r₂⟩ := parts y
    exact application o c p (by unfold n; omega) r₁ r₂ t L R (by unfold n; omega)

theorem goodFor (a : Forces l P) : Good l P 0 := by
  obtain ⟨h,b⟩ := limit l
  have q : Good l P h := deeper b
  clear b
  induction h with
  | zero => exact q
  | succ h ih => exact ih (shallower a q)

theorem good (l : List Tm) (d : Nat) : Good l (Hits d) 0 := goodFor (hitForces l d)

end FrontierResearch.Context
