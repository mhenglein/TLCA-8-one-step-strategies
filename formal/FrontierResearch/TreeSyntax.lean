import FrontierResearch.Diagonal

/-! A bijective Gödel numbering by three tags and triangular pairing. -/
namespace FrontierResearch.TreeCode
open Beta Tm Diagonal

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

def splitPair (n : Nat) := ((Diagonal.unpair n).2,(Diagonal.unpair n).1)

theorem split_pair (i j : Nat) : splitPair (TreeCode.pair i j) = (i,j) := by
  have t (k) : Diagonal.unpair (TreeCode.tri k) = (k,0) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [TreeCode.tri,Diagonal.unpair,Diagonal.across ih 0 k (by omega)]
  unfold splitPair TreeCode.pair
  rw [Diagonal.across (t (i+j)) j i (by omega)]

/-- Executable inverse. Each recursive call divides the code by at least
three before selecting a component of the pair. -/
def inverse (n : Nat) : Tm :=
  if n % 3 = 0 then var (n/3)
  else if n % 3 = 1 then lam (inverse (n/3))
  else
    let p := splitPair (n/3)
    app (inverse p.1) (inverse p.2)
termination_by n
decreasing_by
  all_goals
    have h := Diagonal.smallPair (n/3)
    try simp only [splitPair] at *
    omega

theorem encode_inverse (n : Nat) : encode (inverse n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [inverse]
    split
    · rw [encode]; omega
    split
    · rw [encode,ih (n/3) (by omega)]; omega
    · obtain ⟨x,y,p⟩ := pairOnto (n/3)
      have k := pairLarge x y
      rw [← p,split_pair]
      change encode (app (inverse x) (inverse y)) = n
      rw [encode,ih x (by omega),ih y (by omega)]
      omega

theorem onto (n : Nat) : ∃ x, encode x = n := ⟨_,encode_inverse n⟩

theorem inverse_encode (x : Tm) : inverse (encode x) = x := injective (encode_inverse _)
theorem large (x : Tm) : size x ≤ encode x + 1 := by
  induction x with
  | var i => rw [size,encode]; omega
  | lam x ih => rw [size,encode]; omega
  | app x y ih jh =>
    have := pairLarge (encode x) (encode y)
    rw [size,encode]; omega

end FrontierResearch.TreeCode
