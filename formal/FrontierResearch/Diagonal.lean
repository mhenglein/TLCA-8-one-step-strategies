import FrontierResearch.Boxes

/-! A diagonal argument on syntax. A computable function can be tested
on effectively generated input pairs, observing the size of the output. -/
namespace FrontierResearch.Diagonal
open Beta Tm Boxes Strategy

def numeral (n : Nat) := lam (lam (spine 1 (var 0) n))

def size : Tm → Nat
  | var _ => 1
  | lam b => size b + 1
  | app f x => size f + size x + 1

def ClosedAt (k : Nat) : Tm → Prop
  | var i => i < k
  | lam b => ClosedAt (k+1) b
  | app f a => ClosedAt k f ∧ ClosedAt k a

abbrev Closed := ClosedAt 0

theorem closedSpine {k a t} (h : a < k) (u : ClosedAt k t) (n : Nat) :
    ClosedAt k (spine a t n) := by
  induction n with
  | zero => exact u
  | succ _ ih => exact ⟨h,ih⟩

theorem closedNumeral (n) : Closed (numeral n) :=
  closedSpine (k := 2) (a := 1) (t := var 0) (by decide) (by exact Nat.zero_lt_succ _) n

theorem weaken {t k} (h : ClosedAt k t) : ClosedAt (k+1) t := by
  induction t generalizing k with
  | var => exact Nat.lt_succ_of_lt h
  | lam _ ih => exact ih (k := k+1) h
  | app _ _ ih jh => exact ⟨ih h.1,jh h.2⟩

def B := lam (N 0)
def M (t : Tm) := lam (app (app t (var 0)) (N 0))

theorem closedB : Closed B := by simp [Closed,B,N,D,ClosedAt]

theorem closedM {t} (h : Closed t) : Closed (M t) :=
  ⟨⟨weaken h,Nat.zero_lt_succ _⟩,closedB⟩

theorem applyNumeral (n : Nat) (a : Tm) :
    Multi (app (app (numeral n) (var 0)) a) (spine 0 a n) := by
  have eq : beta (subst (up (betaSub (var 0))) (spine 1 (var 0) n)) a = spine 0 a n := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (app (var 0)) ih
  rw [← eq]
  exact .tail (.tail (.refl _) (.appLeft (.root _ _))) (.root _ _)

theorem tailReach (n : Nat) : Multi (N 0) (tail 0 n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    exact .tail ih ((mem_steps_iff_step (tail 0 n) _).mp (by rw [only]; exact List.mem_cons_self))

theorem unLam {a b} (h : Multi (lam a) b) : ∃ c, b = lam c ∧ Multi a c := by
  induction h with
  | refl => exact ⟨_,rfl,.refl _⟩
  | tail _ e ih =>
    obtain ⟨_,rfl,k⟩ := ih
    cases e with
    | lam s => exact ⟨_,rfl,.tail k s⟩

theorem sizeTail (n) : n ≤ size (tail 0 n) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    change n+1 ≤ size (var 0) + size (tail 0 n) + 1
    omega

def Join (u v : Tm) := ∃ w, Multi u w ∧ Multi v w

def Selector (H : Tm → Tm → Tm) :=
  ∀ u v, Closed u → Closed v → Join u v → Multi u (H u v) ∧ Multi v (H u v)

theorem lower {H : Tm → Tm → Tm} (h : Selector H) {t n}
    (c : Closed t) (p : Multi t (numeral n)) : n ≤ size (H (M t) B) := by
  have run (a : Tm) : Multi (app (app t (var 0)) a) (spine 0 a n) :=
    trans ((p.app (.refl _)).app (.refl _)) (applyNumeral n a)
  obtain ⟨u,v⟩ := h _ _ (closedM c) closedB ⟨_,(run (N 0)).lam,(tailReach n).lam⟩
  obtain ⟨w,e,hw⟩ := unLam v
  obtain ⟨i,rfl⟩ := reduct (i := 0) (k := 0) hw
  obtain ⟨z,f,hz⟩ := unLam u
  rw [e] at f ⊢
  cases Tm.lam.inj f
  exact Nat.le_trans (bound (run (var 1)) hz) (Nat.le_succ_of_le (sizeTail _))

/-- Primitive enumeration of all pairs by diagonals. -/
def unpair : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 => match unpair n with
    | (0,j) => (j+1,0)
    | (i+1,j) => (i,j+1)

theorem across {n k} (e : unpair n = (k,0)) (i j : Nat) (h : i+j = k) :
    unpair (n+j) = (i,j) := by
  induction j generalizing i with
  | zero => subst k; exact e
  | succ j ih =>
    rw [← Nat.add_assoc,unpair,ih (i+1) (by omega)]

theorem pairAll (i j : Nat) : ∃ n, unpair n = (i,j) := by
  have start (k : Nat) : ∃ n, unpair n = (k,0) := by
    induction k with
    | zero => exact ⟨0,rfl⟩
    | succ k ih =>
      obtain ⟨n,h⟩ := ih
      exact ⟨n+k+1,by rw [unpair,across h 0 k (by omega)]⟩
  obtain ⟨n,h⟩ := start (i+j)
  exact ⟨n+j,across h i j rfl⟩

def decode (n : Nat) : Tm :=
  ((terms (unpair n).1)[(unpair n).2]?).getD (var 0)

theorem universal (t : Tm) : ∃ n, decode n = t := by
  obtain ⟨k,h⟩ := syntaxCover.full t
  have m : t ∈ terms k := h k (Nat.le_refl _)
  obtain ⟨j,ej⟩ := List.mem_iff_getElem?.mp m
  obtain ⟨n,e⟩ := pairAll k j
  exact ⟨n,by simp [decode,e,ej]⟩


/-- Inputs are elementary streams of terms. In particular we can enumerate
all pairs and also build syntax around the decoded term and its index. -/
inductive Stream : (Nat → Tm) → Prop
  | constant (t) : Stream (fun _ => t)
  | index : Stream decode
  | left : Stream (fun n => decode (unpair n).1)
  | right : Stream (fun n => decode (unpair n).2)
  | number : Stream numeral
  | apply {f g} : Stream f → Stream g → Stream (fun n => app (f n) (g n))
  | bind {f} : Stream f → Stream (fun n => lam (f n))

/-- Padded syntax numbers. The depth component can be made arbitrarily large. -/
def Codes (n : Nat) (t : Tm) := decode n = t ∧ size t < n

theorem smallPair (n : Nat) : (unpair n).1 + (unpair n).2 ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [unpair]
    split <;> rename_i he <;> rw [he] at ih <;> simp at ih ⊢ <;> omega

theorem hasCode (t : Tm) : ∃ n, Codes n t := by
  obtain ⟨k,h⟩ := syntaxCover.full t
  have m : t ∈ terms (k + size t + 1) := h (k + size t + 1) (by omega)
  obtain ⟨j,ej⟩ := List.mem_iff_getElem?.mp m
  obtain ⟨n,e⟩ := pairAll (k + size t + 1) j
  have le := smallPair n
  rw [e] at le
  exact ⟨n,by simp [Codes,decode,e,ej]; omega⟩

/-- Computability in the Church numeral model, allowing different
algorithms for different computable input streams. A code for the output
must be produced even when those inputs are not convertible. -/
def Computable (H : Tm → Tm → Tm) :=
  ∀ f g, Stream f → Stream g → ∃ t, Closed t ∧ ∀ n, ∃ m,
    Multi (app t (numeral n)) (numeral m) ∧ Codes m (H (f n) (g n))

theorem noSelector (H : Tm → Tm → Tm) (eff : Computable H) : ¬ Selector H := by
  intro sel
  have inputs : Stream (fun n => M (app (decode n) (numeral n))) :=
    .bind (.apply (.apply (.apply .index .number) (.constant _)) (.constant _))
  obtain ⟨t,ct,run⟩ := eff _ _ inputs (.constant B)
  obtain ⟨e,et⟩ := universal t
  obtain ⟨m,h,_,lt⟩ := run e
  simp only [et] at lt
  exact Nat.not_lt_of_ge (lower sel (t := app t (numeral e)) ⟨ct,closedNumeral e⟩ h) lt

end FrontierResearch.Diagonal
