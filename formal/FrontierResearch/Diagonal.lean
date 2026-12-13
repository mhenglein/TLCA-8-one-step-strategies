import FrontierResearch.Boxes

/-! One numerical realizer on all input codes yields an impossible size bound. -/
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

/-- A canonical, injective number for output syntax. -/
def number (x : Tm) : {n // Codes n x} :=
  Cofinal.Probe.seek
    ⟨fun n => List.range (n+1),fun k => ⟨k,fun _ h => List.mem_range.mpr (by omega)⟩⟩
    (fun n => (Cofinal.Probe.check (decode n = x)).both
      (.check (size x < n))) (hasCode x)

theorem decode_number (x : Tm) : decode (number x).val = x := (number x).property.1

/-- A two-number input is a syntax template and a data index. Raw
template leaves 0 and 1 stand for the indexed tree and its Church numeral.
All remaining leaves stand for literal de Bruijn indices. This operation on
codes is not beta substitution. -/
def fill (n : Nat) : Tm → Tm
  | var 0 => decode n
  | var 1 => numeral n
  | var (i+2) => var i
  | lam b => lam (fill n b)
  | app f a => app (fill n f) (fill n a)

def literal : Tm → Tm
  | var i => var (i+2)
  | lam b => lam (literal b)
  | app f a => app (literal f) (literal a)

theorem fill_literal (n : Nat) (t : Tm) : fill n (literal t) = t := by
  induction t with
  | var => rfl
  | lam _ ih => simp [literal,fill,ih]
  | app _ _ ih jh => simp [literal,fill,ih,jh]

def input (p n : Nat) := fill n (decode p)

theorem input_literal (n : Nat) (x : Tm) : input (number (literal x)).val n = x := by
  rw [input,decode_number,fill_literal]

def output (H : Tm → Tm → Tm) (p q m n : Nat) :=
  (number (H (input p n) (input q m))).val

/-- One closed lambda program realizes the numerical function on all
four-tuples. The two templates precede their data, in right-to-left data order. -/
def Computable (H : Tm → Tm → Tm) :=
  ∃ r, Closed r ∧ ∀ p q m n,
    Multi (app (app (app (app r (numeral p)) (numeral q)) (numeral m)) (numeral n))
      (numeral (output H p q m n))

def query (e : Nat) := M (app (decode e) (numeral e))

/-- The lower bound requires only one successful computation. There
is no restriction on the input numeral or the coding of the program. -/
theorem growsPast {r : Tm} (cr : Closed r) {e k : Nat}
    (computes : Multi (app r (numeral e)) (numeral k)) :
    let x := M (app r (numeral e))
    Closed x ∧ Join x B ∧ ∀ z, Multi x z → Multi B z → k < size z := by
  let t := app r (numeral e)
  have run (a : Tm) : Multi (app (app t (var 0)) a) (spine 0 a k) :=
    Strategy.trans ((computes.app (.refl _)).app (.refl _)) (applyNumeral _ _)
  refine ⟨closedM ⟨cr,closedNumeral _⟩, ⟨_,(run (N 0)).lam,(tailReach k).lam⟩,?_⟩
  intro z left right
  obtain ⟨w,rfl,hw⟩ := unLam right
  obtain ⟨i,rfl⟩ := Boxes.reduct (i := 0) (k := 0) hw
  obtain ⟨u,eq,hu⟩ := unLam left
  have eu := Tm.lam.inj eq
  subst u
  exact Nat.lt_succ_of_le (Nat.le_trans (Boxes.bound (run (var 1)) hu) (sizeTail i))

/-- Even a numerical upper bound fails on a fixed family, with the right
input fixed to B. Only closed, joinable instances are needed. -/
theorem defeatsSizeBound (g : Nat → Nat) (r : Tm) (cr : Closed r)
    (computes : ∀ e, Multi (app r (numeral e)) (numeral (g e))) :
    ∃ e, Closed (query e) ∧ Join (query e) B ∧
      ∀ z, Multi (query e) z → Multi B z → g e < size z := by
  let e := (number r).val
  refine ⟨e,?_⟩
  have er : decode e = r := decode_number _
  unfold query
  rw [er]
  exact growsPast cr (computes e)

/-- It suffices to compute the proposed bound along a single template. -/
def patternCode := (number (lam
  (app (app (app (var 0) (var 1)) (var 2)) (literal (N 0))))).val

theorem input_query (e : Nat) : input patternCode e = query e := by
  unfold input patternCode
  rw [decode_number]
  simp only [fill,fill_literal,query,M]

theorem defeatsAtB (f : Tm → Nat) (r : Tm) (cr : Closed r)
    (run : ∀ e, Multi (app r (numeral e)) (numeral (f (input patternCode e)))) :
    ∃ x, Closed x ∧ Join x B ∧
      ∀ z, Multi x z → Multi B z → f x < size z := by
  simp only [input_query] at run
  obtain ⟨e,c,j,h⟩ := defeatsSizeBound (fun e => f (query e)) r cr run
  exact ⟨query e,c,j,h⟩

theorem defeatsSelectorAtB (H : Tm → Tm → Tm) (eff : Computable H) :
    ∃ x, Closed x ∧ Join x B ∧
      ∀ z, Multi x z → Multi B z → size (H x B) < size z := by
  obtain ⟨r,cr,run⟩ := eff
  let q := (number (literal B)).val
  let t := app (app (app r (numeral patternCode)) (numeral q)) (numeral 0)
  have ct : Closed t := ⟨⟨⟨cr,closedNumeral _⟩,closedNumeral _⟩,closedNumeral _⟩
  have right : input q 0 = B := input_literal _ _
  have computes := run patternCode q 0
  unfold output at computes
  rw [right] at computes
  obtain ⟨x,c,j,h⟩ := defeatsAtB (fun u => (number (H u B)).val) t ct computes
  exact ⟨x,c,j,fun z l k => Nat.lt_trans (number _).property.2 (h z l k)⟩

theorem noSelector (H : Tm → Tm → Tm) (eff : Computable H) : ¬ Selector H := by
  intro sel
  obtain ⟨x,c,j,h⟩ := defeatsSelectorAtB H eff
  obtain ⟨l,k⟩ := sel x B c closedB j
  exact (Nat.lt_irrefl _) (h _ l k)

theorem substClosed {k x} (c : ClosedAt k x) (σ : Nat → Tm)
    (h : ∀ i, i < k → σ i = var i) : subst σ x = x := by
  induction x generalizing k σ with
  | var i => exact h i c
  | app _ _ ih jh => rw [subst,ih c.1 σ h,jh c.2 σ h]
  | lam b ih =>
    rw [subst,ih (k := k+1) c]
    intro i hi
    cases i with
    | zero => rfl
    | succ i => rw [up,h i (by omega)]; rfl

theorem discard {x} (c : Closed x) (a : Tm) : Step (app (lam x) a) x := by
  have e : beta x a = x := substClosed c _ (by intros; omega)
  exact (congrArg (Step (app (lam x) a)) e).mp (.root _ _)

/-- The numerical model has inhabitants on all inputs, including bad codes. -/
theorem constant (x : Tm) : Computable (fun _ _ => x) := by
  let t := numeral (number x).val
  have c0 : Closed t := closedNumeral _
  have c1 : Closed (lam t) := weaken c0
  have c2 : Closed (lam (lam t)) := weaken c1
  have c3 : Closed (lam (lam (lam t))) := weaken c2
  refine ⟨lam (lam (lam (lam t))),weaken c3,?_⟩
  intro p q m n
  exact .tail (.tail (.tail (.tail (.refl _)
    (.appLeft (.appLeft (.appLeft (discard c3 _)))))
    (.appLeft (.appLeft (discard c2 _)))) (.appLeft (discard c1 _))) (discard c0 _)

end FrontierResearch.Diagonal
