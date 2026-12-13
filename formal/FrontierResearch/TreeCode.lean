import FrontierResearch.Encoding

/-! A bijective Gödel numbering by three tags and triangular pairing. -/
namespace FrontierResearch.TreeCode
open Beta Tm Recursive Diagonal

def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + n + 1

def pair (x y : Nat) := tri (x+y) + x

theorem triMono {m n} (h : m ≤ n) : tri m ≤ tri n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [tri]; omega

theorem triLarge (i : Nat) : i ≤ tri i := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i => rw [tri]; omega

theorem pairLarge (x y) : x+y ≤ pair x y :=
  Nat.le_trans (triLarge _) (Nat.le_add_right _ _)

theorem pairLt {a b x y} (h : a+b < x+y) : pair a b < pair x y := by
  have k := triMono h
  rw [tri] at k
  unfold pair
  omega

theorem pairInj {a b x y} (h : pair a b = pair x y) : a = x ∧ b = y := by
  have u : a+b = x+y := by
    rcases Nat.lt_trichotomy (a+b) (x+y) with l | e | r
    · exact (Nat.ne_of_lt (pairLt l) h).elim
    · exact e
    · exact (Nat.ne_of_lt (pairLt r) h.symm).elim
  unfold pair at h
  rw [u] at h
  have eq : a = x := Nat.add_left_cancel h
  rw [eq] at u
  exact ⟨eq,Nat.add_left_cancel u⟩

theorem pairOnto (n : Nat) : ∃ x y, pair x y = n := by
  induction n with
  | zero => exact ⟨0,0,rfl⟩
  | succ n ih =>
    obtain ⟨x,y,rfl⟩ := ih
    cases y with
    | zero => exact ⟨0,x+1,by simp [pair,tri]⟩
    | succ y =>
      refine ⟨x+1,y,?_⟩
      unfold pair
      rw [show x+1+y = x+(y+1) by omega]
      omega

def encode : Tm → Nat
  | var i => 3*i
  | lam x => 3*encode x+1
  | app x y => 3*pair (encode x) (encode y)+2

theorem injective {s t} (h : encode s = encode t) : s = t := by
  induction s generalizing t with
  | var i => cases t <;> simp only [encode,Tm.var.injEq] at * <;> omega
  | lam x ih =>
    cases t <;> simp only [encode] at h <;> try omega
    exact congrArg lam (ih (by omega))
  | app x y ih jh =>
    cases t with
    | var | lam => simp only [encode] at h; omega
    | app u v =>
      simp only [encode] at h
      obtain ⟨a,b⟩ := pairInj (show pair (encode x) (encode y) =
        pair (encode u) (encode v) by omega)
      rw [ih a,jh b]

theorem onto (n : Nat) : ∃ x, encode x = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases (show n = 3*(n/3) ∨ n = 3*(n/3)+1 ∨ n = 3*(n/3)+2 by omega) with e|e|e
    · exact ⟨var (n/3),e.symm⟩
    · obtain ⟨x,h⟩ := ih (n/3) (by omega)
      exact ⟨lam x,by rw [encode,h]; omega⟩
    · obtain ⟨a,b,p⟩ := pairOnto (n/3)
      have k := pairLarge a b
      obtain ⟨x,h⟩ := ih a (by omega)
      obtain ⟨y,j⟩ := ih b (by omega)
      exact ⟨app x y,by rw [encode,h,j,p]; omega⟩

theorem large (x : Tm) : size x ≤ encode x + 1 := by
  induction x with
  | var i => rw [size,encode]; omega
  | lam x ih => rw [size,encode]; omega
  | app x y ih jh =>
    have := pairLarge (encode x) (encode y)
    rw [size,encode]; omega

theorem addRec : Binary Nat.add := by
  apply totalOfRun plus
  intro x
  change run plus x (x 0 + x 1)
  rw [Nat.add_comm]
  exact plusRun _

theorem triRec : Unary tri := by
  apply iterateRec _ (f := fun i v => v+i+1)
  · exact successor.sub (addRec.sub (projRec 1) (projRec 0))
  · intro i; rfl

theorem pairRec : Binary pair :=
  addRec.sub (triRec.sub addRec) (projRec 0)

theorem triple : Unary (fun n => 3*n) := by
  have h : Unary (fun n => n+(n+n)) := addRec.sub (projRec 0) (addRec.sub (projRec 0) (projRec 0))
  rw [show (fun n : Nat => 3*n) = (fun n => n+(n+n)) from funext fun _ => by omega]
  exact h

def coding : Coding where
  code := encode
  abs x := 3*x+1
  ap x y := 3*pair x y+2
  bound := Nat.succ
  absRec := successor.sub triple
  apRec := successor.sub (successor.sub (triple.sub pairRec))
  boundRec := successor
  absCode _ := rfl
  apCode _ _ := rfl
  large := large

theorem noBound (f : Nat → Nat) (hf : Unary f) :
    ∃ x, Closed x ∧ Join x B ∧ ∀ z, Multi x z → Multi B z → f (encode x) < size z :=
  coding.noBound f hf

theorem noSelector :
    ¬ ∃ F : Nat → Nat → Nat, Binary F ∧
      ∀ x, Closed x → Join x B →
        ∃ z, Multi x z ∧ Multi B z ∧ F (encode x) (encode B) = encode z := by
  rintro ⟨F,h,good⟩
  exact coding.noSelector F h good

end FrontierResearch.TreeCode
