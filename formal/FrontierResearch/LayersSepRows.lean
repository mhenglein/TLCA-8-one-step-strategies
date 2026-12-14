import FrontierResearch.LayersSepKeys

/-! A row and a column each have one key. Once the opposite key is
given, the whole local projection, including the size, is determined. -/
namespace FrontierResearch.Layers.Sep

variable {K : Nat} {X Y U V : Type}

abbrev Local {c : Bool} (A : Side K c) := Amt K × A.D

variable {L : X → Side K true} {R : Y → Side K false}

abbrev Family (L : X → Side K true) (R : Y → Side K false) :=
  ∀ x y, Val (L x) (R y)

structure Rows (T : Type) (w : Family L R) where
  lx : X → T
  ry : Y → T
  left : ∀ x, T → Local (L x)
  right : ∀ y, T → Local (R y)
  atL : ∀ x y, (w x y).left = left x (ry y)
  atR : ∀ x y, (w x y).right = right y (lx x)

variable {w f v : Family L R}

/-- On bumping a variable the original keys suffice. -/
def Rows.bump (a : Rows U w) (d : Mark) :
    Rows U (fun x y => Val.bump d (w x y)) where
  lx := a.lx
  ry := a.ry
  left x k := ((a.left x k).1,(L x).raise d (a.left x k).2)
  right y k := ((a.right y k).1,(R y).raise d (a.right y k).2)
  atL x y := by rw [← a.atL]; rfl
  atR x y := by rw [← a.atR]; rfl

def reply {c : Bool} (A : Side K c) (f v : Local A) : Reply K :=
  (A.fires f.2,(A.call f.2 v).1)

def appL (A : Side K true) (d : Mark) (f v : Local A) (r : Reply K) : Local A :=
  if A.fires f.2 then
    let u := A.call f.2 v
    (u.1,A.raise d u.2)
  else if r.1 then (r.2,A.raise d A.blank)
  else (cap K (f.1.val + v.1.val + 1),A.raise d A.blank)

def appR (B : Side K false) (d : Mark) (f v : Local B) (l : Reply K) : Local B :=
  if l.1 then (l.2,B.raise d B.blank)
  else if B.fires f.2 then
    let u := B.call f.2 v
    (u.1,B.raise d u.2)
  else (cap K (f.1.val + v.1.val + 1),B.raise d B.blank)

theorem appLeft {A : Side K true} {B : Side K false} (d : Mark) (p q : Val A B) :
    (Val.app d p q).left = appL A d p.left q.left (reply B p.right q.right) := by
  cases h : A.fires p.l <;> cases g : B.fires p.r <;>
    simp [Val.app,appL,reply,Val.left,Val.right,h,g,Val.fromL,Val.fromR,Val.plain,Val.bump]

theorem appRight {A : Side K true} {B : Side K false} (d : Mark) (p q : Val A B) :
    (Val.app d p q).right = appR B d p.right q.right (reply A p.left q.left) := by
  cases h : A.fires p.l <;> cases g : B.fires p.r <;>
    simp [Val.app,appR,reply,Val.left,Val.right,h,g,Val.fromL,Val.fromR,Val.plain,Val.bump]

def Rows.app (a : Rows U f) (b : Rows V v) (d : Mark) :
    Rows (Combine K U V) (fun x y => Val.app d (f x y) (v x y)) where
  lx x := (a.lx x,b.lx x,fun i j => reply (L x) (a.left x i) (b.left x j))
  ry y := (a.ry y,b.ry y,fun i j => reply (R y) (a.right y i) (b.right y j))
  left x k := appL (L x) d (a.left x k.1) (b.left x k.2.1) (k.2.2 (a.lx x) (b.lx x))
  right y k := appR (R y) d (a.right y k.1) (b.right y k.2.1) (k.2.2 (a.ry y) (b.ry y))
  atL x y := by rw [appLeft,a.atL,b.atL,a.atR,b.atR]
  atR x y := by rw [appRight,a.atR,b.atR,a.atL,b.atL]

end FrontierResearch.Layers.Sep
