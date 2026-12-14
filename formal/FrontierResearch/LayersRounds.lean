import FrontierResearch.LayersEval

/-! A round develops the chosen redexes inside out. For two independent
budgets select on one projection alone. The initial condition ensures
there is never a choice of both colours at the same redex. -/
namespace FrontierResearch.Layers
namespace LT

variable {α : Type}

def redex (P : α → Prop) : LT α → Prop
  | .lam q _ => P q
  | _ => True

def every (P : α → Prop) : LT α → Prop
  | .var _ _ => True
  | .lam _ b => every P b
  | .app _ f a => redex P f ∧ every P f ∧ every P a

def labels (P : α → Prop) : LT α → Prop
  | .var q _ => P q
  | .lam q b => P q ∧ labels P b
  | .app q f a => P q ∧ labels P f ∧ labels P a

/-- Decide whether to contract before developing the children. -/
def dev (mix : α → α → α) (next : α → α) (test : α → Bool) : LT α → LT α
  | .var q i => .var q i
  | .lam q b => .lam q (dev mix next test b)
  | .app d f a =>
    let u := dev mix next test f
    let v := dev mix next test a
    match f, u with
    | .lam q _, .lam _ b => if test q then contract mix next d q b v else .app d u v
    | _, _ => .app d u v

def rep (f : LT α → LT α) (x : LT α) : Nat → LT α
  | 0 => x
  | k+1 => f (rep f x k)

end LT

def select (c : Bool) (q : Mark) : Bool := decide (0 < q.budget c)
def round (c : Bool) : Timed → Timed := LT.dev Mark.mix Mark.next (select c)
def split (t : Timed) := t.every (fun q => q.l = 0 ∨ q.r = 0)
def fresh (t : Timed) := t.labels (fun q => q.time = 0)
def square (t : Timed) (i j : Nat) := LT.rep (round false) (LT.rep (round true) t i) j

def Timings : Prop :=
  ∀ (t : Timed), split t → fresh t → ∀ i j,
    Cofinal.Path (Fire i j) t (square t i j) ∧ Finished i j (square t i j)

end FrontierResearch.Layers
