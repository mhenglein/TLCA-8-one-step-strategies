import FrontierResearch.RotorFixed

/-! Numerical computation without an oracle for return times.
The loop that fills the slots runs for exactly p+1 iterations. -/
namespace FrontierResearch.Rotor
open Beta Tm Eff Strategy Cofinal Proper
variable {δ : Type} {a m n : δ → Nat} {u v : δ → Tm}

def advance (t : Tm × Tm) := (app (lift t.1) (var 0),lift t.2)

def spine (f x : Tm) (n : Nat) := System.iterate advance (f,x) n

theorem expand (f x : Tm) (k : Nat) :
    push k f x = closeN (app (spine f x k).1 (spine f x k).2) k := by
  induction k generalizing f x with
  | zero => rfl
  | succ k ih =>
    have e : spine f x (k+1) = spine (app (lift f) (var 0)) (lift x) k := by
      clear ih
      induction k with
      | zero => rfl
      | succ k h => exact congrArg advance h
    rw [push,ih,e]
    rfl

theorem liftCode (h : C a u) : C a (fun i => lift (u i)) :=
  h.tmShift.congr fun _ => shift_eq _

theorem closeCode (h : C a u) (k : C a n) : C a (fun i => closeN (u i) (n i)) :=
  C.orbit (C.id Tm).tmLam h k

theorem spineCode (f : C a u) (x : C a v) (k : C a n) :
    C a (fun i => spine (u i) (v i) (n i)) := by
  let s (z : δ × Nat) := spine (u z.1) (v z.1) z.2
  refine C.iter (fun i => spine (u i) (v i)) (f.pair x) ?_ k
  let a' (z : δ × Nat) := TreeCode.pair (a z.1) (TreeCode.pair z.2 (code (s z)))
  have b : C a' s := C.ofCode _ (C.right.rebase C.right)
  exact ((liftCode b.fst).tmApp (C.const _ (var 0))).pair (liftCode b.snd)

theorem pushCode (k : C a n) (f : C a u) (x : C a v) :
    C a (fun i => push (n i) (u i) (v i)) := by
  have b := spineCode f x k
  exact (closeCode (b.fst.tmApp b.snd) k).congr fun i => (expand _ _ _).symm

theorem turnCode (k : C a n) (f : C a u) : C a (fun i => turn (n i) (u i)) :=
  (pushCode k ((liftCode f).tmApp (liftCode f)) (C.const _ (var 0))).tmLam

def assemble (x : Tm) (p : Nat) : Nat → Tm
  | 0 => base p
  | j+1 => push (p-j) (assemble x p j) (mark (Ray.stage x j))

theorem assembleEq (x : Tm) (p j k : Nat) (h : p+1 = k+j) :
    assemble x p j = build (base p) k (phases x j) := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    rw [assemble,ih (k+1) (by omega),show p-j=k by omega]
    rfl

theorem packCode (x : C a u) (k : C a n) :
    C a (fun i => pack (u i) (n i)) := by
  let f (i : δ) := assemble (u i) (n i)
  suffices C a (fun i => f i (n i+1)) from this.congr fun i => assembleEq _ _ _ 0 (by omega)
  refine C.iter f (turnCode k (turnCode k (C.const _ (var 0))).tmLam) ?_ k.succ
  let a' (z : δ × Nat) := TreeCode.pair (a z.1) (TreeCode.pair z.2 (code (f z.1 z.2)))
  have j : C a' Prod.snd := C.left.rebase C.right
  have prev : C a' (fun z => f z.1 z.2) := C.ofCode _ (C.right.rebase C.right)
  have t := C.orbit syntaxOps.star ((x.reindex Prod.fst).rebase C.left) j
  exact pushCode (((k.reindex Prod.fst).rebase C.left).sub j) prev ((C.const _ (var 0)).tmApp t)

theorem product (k : C a n) (l : C a m) : C a (fun i => n i * m i) := by
  refine C.iter (fun i j => n i * j) ?_ ?_ l
  · exact (C.const _ (0 : Nat)).congr fun i => (Nat.mul_zero _).symm
  let a' (z : δ × Nat) := TreeCode.pair (a z.1) (TreeCode.pair z.2 (n z.1 * z.2))
  have prev : C a' (fun z => n z.1 * z.2) := C.right.rebase C.right
  exact (prev.add ((k.reindex Prod.fst).rebase C.left)).congr fun z => (Nat.mul_succ _ _).symm

end FrontierResearch.Rotor
