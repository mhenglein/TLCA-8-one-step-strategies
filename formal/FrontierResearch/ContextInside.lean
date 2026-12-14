import FrontierResearch.ContextChallenge

/-! Take the weak head prefix of a subterm reduction in the original frame. Uniform escape of its test path lets us do this before considering the internal suffix. -/
namespace FrontierResearch.Context
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open LiftHead (Walk)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j o : Nat} {l : List Tm}

variable {F J : Tm → Tm}

variable {h r : Nat} {P : Nat → Tm → Prop} {s : Tm}

theorem Bad.inside (e : Bad l P k F J) (c : Frame o h k F) (g : Frame o h k J)
    (p : Along r F J) (a : Forces l P) (i : Nat) :
    ∃ s u v, Trouble l P k F J i s u v ∧ Path Inner u v := by
  obtain ⟨K,m,t,o⟩ := e.probe c g p a
  obtain ⟨b,a⟩ := limit l
  obtain ⟨n,j,q⟩ := enlarge K k (i+b)
  obtain ⟨s,u,v,w⟩ := e n
  obtain ⟨x,y,z⟩ := standard w.reduce
  have big : ∀ v, Path Head u v → i+b ≤ size v := by
    intro v h
    exact q v (Seal.within w.scope (headRed h))
      (w.tall _ ((t u).1.path.trans (followPath o h)))
  have tall : Tall (i+b) u := big
  have reach := w.enter.trans (((tall.path y).lift c).avoid
    (fun x h => Nat.lt_of_lt_of_le (a _ h) (Nat.le_add_left _ _)))
  have ib := Nat.le_trans (Nat.le_add_right i b) j
  have ix := Nat.le_trans (Nat.le_add_right i b) (big x y)
  exact ⟨s,x,v,⟨Seal.within w.scope (headRed y),ix,Nat.le_trans ib w.far,
    insideRed z,reach,protectedPrefix t o w.tall y ib ix,w.remote.smaller ib,fun j e => w.test j (Nat.le_trans e ib)⟩,z⟩

theorem parts (p : Path Inner (x ⬝ a) v) :
    ∃ y b, v = y ⬝ b ∧ G.Red x y ∧ G.Red a b := by
  apply p.snocInd (motive := fun v => ∃ y b, v = y ⬝ b ∧ G.Red x y ∧ G.Red a b)
    ⟨_,_,rfl,.nil _,.nil _⟩
  rintro _ _ _ ⟨f,t,rfl,g,k⟩ e
  cases e with
  | left j => exact ⟨_,_,rfl,g.trans (.one (Ray.edge j.step)),k⟩
  | right j => exact ⟨_,_,rfl,g,k.trans (.one (Ray.edge j))⟩

theorem insideLam (p : Path Inner (lam x) v) :
    ∃ y, v = lam y ∧ G.Red x y := by
  apply p.snocInd (motive := fun v => ∃ y, v = lam y ∧ G.Red x y) ⟨_,rfl,.nil _⟩
  rintro _ _ _ ⟨t,rfl,g⟩ e
  cases e with
  | lam j => exact ⟨_,rfl,g.trans (.one (Ray.edge j))⟩

theorem Trouble.blocked (e : Trouble l P k F J n s u v) (c : Frame o h k F)
    (p : Along r F J) (b : ∀ y ∈ l, size y < i) (a : r ≤ n) (q : High i u v) :
    False :=
  (e.remote _ _ (Nat.zero_le _) (.nil _)).2 r _ a (p v)
    (e.enter.trans ((q.lift c).avoid b))

end FrontierResearch.Context
