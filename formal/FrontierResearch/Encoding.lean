import FrontierResearch.RecursiveControls

/-! A direct diagonal for ordinary arithmetic tree codes.
The algorithm need only agree with some common reduct at each joinable
closed input, always paired with B. No template decoder appears here. -/
namespace FrontierResearch.Recursive
open Beta Tm Boxes Diagonal

def Binary (f : Nat → Nat → Nat) := TotalRecursive (n := 2) (fun x => f (x 0) (x 1))

theorem projRec {n} (i : Fin n) : TotalRecursive (n := n) (fun x => x i) :=
  totalOfRun (.proj i) (fun x => by rw [run])

theorem successor : Unary Nat.succ :=
  totalOfRun .succ (fun x => by rw [run])

theorem Unary.sub {n} {f} {g : Args n → Nat} (hf : Unary f) (hg : TotalRecursive g) :
    TotalRecursive (n := n) (fun x => f (g x)) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  apply totalOfRun (.comp p (fun _ => q))
  intro x
  rw [run]
  exact ⟨fun _ => g x,fun _ => (hq _ _).mpr rfl,(hp _ _).mpr rfl⟩

theorem Binary.sub {n} {f} {g h : Args n → Nat}
    (hf : Binary f) (hg : TotalRecursive g) (hh : TotalRecursive h) :
    TotalRecursive (n := n) (fun x => f (g x) (h x)) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  obtain ⟨r,hr⟩ := hh
  apply totalOfRun (.comp p (push q (fun _ => r)))
  intro x
  rw [run]
  refine ⟨push (g x) (fun _ => h x),?_,(hp _ _).mpr rfl⟩
  intro i
  cases i using Fin.cases with
  | zero => exact (hq _ _).mpr rfl
  | succ i => exact (hr _ _).mpr rfl

theorem iterateRec (g : Nat → Nat) {f} (hf : Binary f)
    (eq : ∀ i, g (i+1) = f i (g i)) : Unary g := by
  obtain ⟨p,hp⟩ := hf
  apply totalOfRun (.recn (constant 0 (g 0)) p)
  intro x
  rw [run]
  generalize x 0 = k
  induction k with
  | zero => exact .start (constantRun _ _)
  | succ i ih =>
    rw [eq]
    exact .more ih ((hp _ _).mpr rfl)

/-- Only the two constructor operations and a numerical majorant are needed.
The proof works even without assuming an inverse to the coding. -/
structure Coding where
  code : Tm → Nat
  abs : Nat → Nat
  ap : Nat → Nat → Nat
  bound : Nat → Nat
  absRec : Unary abs
  apRec : Binary ap
  boundRec : Unary bound
  absCode : ∀ x, abs (code x) = code (lam x)
  apCode : ∀ x y, ap (code x) (code y) = code (app x y)
  large : ∀ x, size x ≤ bound (code x)

namespace Coding
variable (c : Coding)

theorem bodyRec : Unary (fun n => c.code (spine 1 (var 0) n)) := by
  apply iterateRec _ (f := fun _ b => c.ap (c.code (var 1)) b)
  · exact c.apRec.sub (totalConstant 2 _) (projRec 1)
  · intro i
    rw [spine,c.apCode]

theorem numeralRec : Unary (fun n => c.code (numeral n)) := by
  have h : Unary (fun n => c.abs (c.abs (c.code (spine 1 (var 0) n)))) :=
    c.absRec.sub (c.absRec.sub c.bodyRec)
  simpa only [c.absCode,numeral] using h

def build (e : Nat) :=
  c.abs (c.ap (c.ap (c.ap e (c.code (numeral e))) (c.code (var 0))) (c.code (N 0)))

theorem buildRec : Unary c.build :=
  c.absRec.sub (c.apRec.sub
    (c.apRec.sub (c.apRec.sub (projRec 0) c.numeralRec) (totalConstant 1 _))
    (totalConstant 1 _))

theorem buildCode (r : Tm) : c.build (c.code r) = c.code (M (app r (numeral (c.code r)))) := by
  simp only [build,c.absCode,c.apCode,M]

theorem noBound (f : Nat → Nat) (hf : Unary f) :
    ∃ x, Closed x ∧ Join x B ∧ ∀ z, Multi x z → Multi B z → f (c.code x) < size z := by
  have h : Unary (fun n => f (c.build n)) := hf.sub c.buildRec
  obtain ⟨r,cr,run⟩ := unaryProgram h
  have s := run (c.code r)
  rw [c.buildCode] at s
  exact ⟨_,growsPast cr s⟩

theorem noSelector (F : Nat → Nat → Nat) (hF : Binary F) :
    ¬ ∀ x, Closed x → Join x B →
      ∃ z, Multi x z ∧ Multi B z ∧ F (c.code x) (c.code B) = c.code z := by
  intro good
  have recF : Unary (fun n => c.bound (F n (c.code B))) :=
    c.boundRec.sub (hF.sub (projRec 0) (totalConstant 1 _))
  obtain ⟨x,cx,j,big⟩ := c.noBound _ recF
  obtain ⟨z,xz,bz,e⟩ := good x cx j
  have h := big z xz bz
  rw [e] at h
  exact Nat.not_lt_of_le (c.large z) h

end Coding
end FrontierResearch.Recursive
