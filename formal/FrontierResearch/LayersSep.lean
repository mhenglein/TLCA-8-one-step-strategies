import FrontierResearch.LayersSepRows

/-! A local abstraction runs the body on every local input. Enlarge
the local parameter by that input so a single opposite key works for
the whole table and for its size at the blank argument. -/
namespace FrontierResearch.Layers
namespace Sep
variable {K : Nat} {X Y : Type} {c : Bool}
variable {L : X → Side K true} {R : Y → Side K false}

abbrev More (F : X → Side K c) := (x : X) × Local (F x)
abbrev extend (F : X → Side K c) : More F → Side K c := fun p => F p.1

abbrev Envs (L : X → Side K true) (R : Y → Side K false) :=
  ∀ x y, Env (L x) (R y)

abbrev Inputs (e : Envs L R) := ∀ i, Rows (Amt K) (fun x y => e x y i)

def underL (e : Envs L R) : Envs (extend L) R :=
  fun p y => push (e p.1 y) (Val.fromL p.2)

def underR (e : Envs L R) : Envs L (extend R) :=
  fun x p => push (e x p.1) (Val.fromR p.2)

variable {e : Envs L R}

def inputsL (a : Inputs e) : Inputs (underL e)
  | 0 => {
      lx := fun p => p.2.1
      ry := fun _ => cap K 0
      left := fun p _ => p.2
      right := fun y k => (k,(R y).blank)
      atL := fun _ _ => rfl
      atR := fun _ _ => rfl }
  | i+1 => {
      lx := fun p => (a i).lx p.1
      ry := (a i).ry
      left := fun p => (a i).left p.1
      right := (a i).right
      atL := fun p y => (a i).atL p.1 y
      atR := fun p y => (a i).atR p.1 y }

def inputsR (a : Inputs e) : Inputs (underR e)
  | 0 => {
      lx := fun _ => cap K 0
      ry := fun p => p.2.1
      left := fun x k => (k,(L x).blank)
      right := fun p _ => p.2
      atL := fun _ _ => rfl
      atR := fun _ _ => rfl }
  | i+1 => {
      lx := (a i).lx
      ry := fun p => (a i).ry p.1
      left := (a i).left
      right := fun p => (a i).right p.1
      atL := fun x p => (a i).atL x p.1
      atR := fun x p => (a i).atR x p.1 }

def make (A : Side K c) (d : Mark) (body : Local A → Local A) : Local A :=
  (cap K ((body (cap K 1,A.blank)).1.val + 1),A.abs d body)

theorem lamLeft {A : Side K true} {B : Side K false} (d : Mark)
    (h : Val A B → Val A B) :
    (Val.lam d h).left = make A d (fun v => (h (Val.fromL v)).left) := rfl

theorem lamRight {A : Side K true} {B : Side K false} (d : Mark)
    (h : Val A B → Val A B) :
    (Val.lam d h).right = make B d (fun v => (h (Val.fromR v)).right) := rfl

abbrev measures (e : Envs L R) (t : Timed) : Family L R :=
  fun x y => eval (e x y) t

def abstractRows {U : Type} {b : Timed} (d : Mark)
    (a : Rows U (measures (underL e) b)) (r : Rows U (measures (underR e) b)) :
    Rows U (measures e (.lam d b)) where
  lx := r.lx
  ry := a.ry
  left x k := make (L x) d (fun v => a.left ⟨x,v⟩ k)
  right y k := make (R y) d (fun v => r.right ⟨y,v⟩ k)
  atL x y := by
    rw [measures,eval,lamLeft]
    exact congrArg (make (L x) d) (funext fun v => a.atL ⟨x,v⟩ y)
  atR x y := by
    rw [measures,eval,lamRight]
    exact congrArg (make (R y) d) (funext fun v => r.atR x ⟨y,v⟩)

theorem splitRows (t : Timed) (a : Inputs e) :
    Nonempty (Rows (Key K t.erase) (measures e t)) := by
  induction t generalizing X Y with
  | var d i => exact ⟨(a i).bump d⟩
  | lam d b ih =>
    obtain ⟨l⟩ := ih (inputsL a)
    obtain ⟨r⟩ := ih (inputsR a)
    exact ⟨abstractRows d l r⟩
  | app d f v ih jh =>
    obtain ⟨l⟩ := ih a
    obtain ⟨r⟩ := jh a
    exact ⟨l.app r d⟩

def initial (L : X → Side K true) (R : Y → Side K false) : Envs L R :=
  fun _ _ _ => Val.plain 1

def inputs (L : X → Side K true) (R : Y → Side K false) : Inputs (initial L R) :=
  fun _ => {
    lx := fun _ => cap K 0
    ry := fun _ => cap K 0
    left := fun x _ => (cap K 1,(L x).blank)
    right := fun y _ => (cap K 1,(R y).blank)
    atL := fun _ _ => rfl
    atR := fun _ _ => rfl }

end Sep

theorem separation : Separation := by
  refine ⟨Sep.bound,fun K L R t => ?_⟩
  obtain ⟨a⟩ := Sep.splitRows t (Sep.inputs L R)
  obtain ⟨k,h,g⟩ := Sep.numbered t.erase K
  refine ⟨fun i => k (a.lx i),fun i => h _,fun i i' e j => ?_⟩
  have f := g _ _ e
  have r := (a.atR i j).trans ((congrArg (a.right j) f).trans (a.atR i' j).symm)
  exact congrArg (fun v => v.1.val) r

end FrontierResearch.Layers
