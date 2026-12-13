import FrontierResearch.ContextFrame

/-! A failed uniform bound forces the variable in the hole to be exposed, without first making separate copies. -/
namespace FrontierResearch.Context
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open LiftHead (Walk)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j o : Nat} {l : List Tm}

variable {F J : Tm → Tm}

variable {h d r : Nat} {s : Tm}

/-- The bad configuration for one proposed size bound. A starting
point s already has access to the left frame. No short projection
reaches the right frame or a short prefix there. -/
structure Trouble (l : List Tm) (d k : Nat) (F J : Tm → Tm) (n : Nat)
    (s u v : Tm) : Prop where
  scope : ClosedAt k u
  large : n ≤ size u
  far : n ≤ size v
  reduce : G.Red u v
  enter : Avoid l s (F u)
  tall : Tall n (F u)
  remote : Remote l s (J v) n
  hit : ∃ z, Path Head (J v) z ∧ size z ≤ d

theorem Trouble.less (e : Trouble l d k F J n s u v) (b : m ≤ n) :
    Trouble l d k F J m s u v :=
  ⟨e.scope,Nat.le_trans b e.large,Nat.le_trans b e.far,e.reduce,e.enter,
    fun _ q => Nat.le_trans b (e.tall _ q),e.remote.smaller b,e.hit⟩

def Bad (l : List Tm) (d k : Nat) (F J : Tm → Tm) :=
  ∀ n, ∃ s u v, Trouble l d k F J n s u v

theorem Bad.exposes (e : Bad l d k F J) (c : Frame o h k J) :
    Exposes o (J (var k)) := by
  obtain ⟨s,u,v,q⟩ := e (d+1)
  obtain ⟨z,w,i⟩ := q.hit
  rcases (c.one.cover q.far).observe w (Nat.lt_succ_of_le i) with a|⟨t,p,b⟩
  · exact a
  obtain ⟨j,o⟩ := ReturnHead.length p
  obtain ⟨s',u',v',q'⟩ := e (j+size t+1)
  obtain ⟨y,w',g⟩ := (c.one.cover q'.far).walk o
  cases g.plain b
  have := (q'.remote _ _ (by omega) w').1
  omega

theorem Trouble.noCopy {K : Tm → Tm} (e : Trouble l d k F J n s u v)
    (w : Trace F K m) (p : Along r F J)
    (a : ∀ z ∈ l, size z < n) (b : m ≤ n) (c : r ≤ n) (q : Bypass K) : False := by
  have access := e.enter.trans (High.avoid ((e.tall.path (w u).1.path).trans
    (q.path e.large e.far e.reduce)) a)
  obtain ⟨i,z,h,j,o⟩ := (p v).project (w v).1
  exact (e.remote _ _ (Nat.le_trans h b) j).2 r _ c o access

theorem Bad.probe (e : Bad l d k F J) (c : Frame o h k F) (g : Frame o h k J)
    (p : Along r F J) : ∃ K m, Trace F K m ∧ Looks K := by
  obtain ⟨y,w,a⟩ := (e.exposes g).pull (p (var k)).red
  obtain ⟨K,m,t,j⟩ := test c.one w a
  rcases j with j|j
  · exact ⟨K,m,t,j⟩
  obtain ⟨z,b⟩ := limit l
  obtain ⟨_,_,_,q⟩ := e (z+r+m)
  exact (q.noCopy t p (fun y i => by have := b y i; omega) (by omega) (by omega) j).elim

end FrontierResearch.Context
