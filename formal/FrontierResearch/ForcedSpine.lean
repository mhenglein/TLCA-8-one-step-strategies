import FrontierResearch.OriginsExample

/-! Normal terms and redexes with one possible contraction. -/
namespace FrontierResearch.Forced
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
open Ray (stage)
open Root (Member)
open Diagonal (size Closed ClosedAt)
open Delay (constSub anyScope)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v w a b t f g : Tm} {n m k i j : Nat} {l d : List Tm}

def Normal (x : Tm) := steps x = [] ∧ star x = x

theorem Normal.no (p : Normal x) (s : Step x y) : False := by
  have e := (mem_steps_iff_step _ _).mpr s
  rw [p.1] at e
  cases e

theorem Normal.bind (p : Normal x) : Normal (lam x) := by
  simp [Normal,steps,star,p.1,p.2]

theorem Normal.body (p : Normal (lam x)) : Normal x := by
  simpa [Normal,steps,star] using p

theorem Normal.apply (p : Normal f) (q : Normal a) (h : ∀ b, f ≠ lam b) :
    Normal (f ⬝ a) := by
  have e : steps (f ⬝ a) = [] := by
    rw [steps,p.1,q.1]
    cases f with
    | lam => exact (h _ rfl).elim
    | _ => rfl
  refine ⟨e,?_⟩
  cases f with
  | lam => exact (h _ rfl).elim
  | _ => rw [star,p.2,q.2] <;> simp

structure Sole (x y : Tm) : Prop where
  head : Head x y
  dev : star x = y
  only : ∀ {z}, Step x z → z = y

theorem Sole.root (p : Normal (lam x)) (q : Normal a) :
    Sole (lam x ⬝ a) (beta x a) := by
  refine ⟨.root _ _,by rw [star,p.body.2,q.2],?_⟩
  intro z e
  cases e with
  | root => rfl
  | appLeft s => exact (p.no s).elim
  | appRight s => exact (q.no s).elim

theorem Sole.left (p : Sole x y) (q : Normal a) : Sole (x ⬝ a) (y ⬝ a) := by
  have h := p.head
  refine ⟨.left h,?_,?_⟩
  · cases h <;> rw [star,p.dev,q.2] <;> simp
  intro z e
  cases e with
  | root => cases h
  | appLeft s => rw [p.only s]
  | appRight s => exact (q.no s).elim

def push (f a : Tm) : Nat → Tm
  | 0 => f
  | n+1 => push f a n ⬝ a

def binders : Nat → Tm → Tm
  | 0, x => x
  | n+1, x => lam (binders n x)

theorem pushed (x a n) : push x a (n+1) = push (x ⬝ a) a n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· ⬝ a) ih

theorem Sole.push (p : Sole x y) (q : Normal a) (n) :
    Sole (Forced.push x a n) (Forced.push y a n) := by
  induction n with
  | zero => exact p
  | succ n ih => exact ih.left q

theorem closedBind (p : Closed x) (n) : Closed (binders n x) := by
  induction n with
  | zero => exact p
  | succ n ih => exact anyScope ih 1

theorem normalBind (p : Normal x) (n) : Normal (binders n x) := by
  induction n with
  | zero => exact p
  | succ n ih => exact ih.bind

theorem skip (p : Normal x) (c : Closed x) (q : Normal a) (n j) :
    Sole (push (binders (n+1) x) a (j+1)) (push (binders n x) a j) := by
  rw [pushed]
  have h := Sole.root (normalBind p n).bind q
  rw [beta,constSub (closedBind c n)] at h
  exact h.push q j

end FrontierResearch.Forced
