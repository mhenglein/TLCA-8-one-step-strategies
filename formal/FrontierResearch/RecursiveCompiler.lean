import FrontierResearch.RecursiveCode
import FrontierResearch.RecursiveTerms
import FrontierResearch.Numerals

/-!
A compiler from the numerical schemes to closed beta computations.
Only the direction needed for impossibility is claimed. When a program
returns y the translation reduces to the numeral y. An unused divergent
subcomputation need not be forced by beta reduction.
-/
namespace FrontierResearch.Recursive
open Beta Tm Expr Diagonal

variable {n : Nat} {α : Type}
abbrev Inputs (α : Type) (n : Nat) := Fin n → Expr α

def inc : Value := ⟨Numerals.succ,Numerals.closedSucc⟩
def dec : Value := ⟨Numerals.pred,Numerals.closedPred⟩
def checkZero : Value := ⟨Numerals.branch,Numerals.closedBranch⟩

def previous : Body α := lit dec ·ₑ arg
def callPrev : Body α := self ·ₑ previous
def callNext : Body α := self ·ₑ (lit inc ·ₑ arg)

def choose (test yes no : Body α) : Body α :=
  lit checkZero ·ₑ test ·ₑ yes ·ₑ no

/-- The two extra variables name the recursive driver and its counter.
All other parameters keep their original values. -/
def compile : {α : Type} → {n : Nat} → Code n → Inputs α n → Expr α
  | _, _, .zero, _ => lit (num 0)
  | _, _, .succ, xs => lit inc ·ₑ xs 0
  | _, _, .proj i, xs => xs i
  | _, _, .comp f gs, xs => compile f (fun i => compile (gs i) xs)
  | _, _, .recn b s, xs =>
    let params := fun i => lift (rest xs i)
    loop (choose arg (compile b params) (compile s (push previous (push callPrev params)))) (xs 0)
  | _, _, .mu f, xs =>
    let params := fun i => lift (xs i)
    loop (choose (compile f (push arg params)) arg callNext) (lit (num 0))

def Reads (ρ : α → Value) (xs : Inputs α n) (v : Args n) :=
  ∀ i, eval ρ (xs i) ⟶* num (v i)

theorem Reads.pushArg {ρ : α → Value} {xs : Inputs α n} {v : Args n}
    {x : Expr α} {i : Nat} (head : eval ρ x ⟶* num i) (tail : Reads ρ xs v) :
    Reads ρ (push x xs) (push i v) := by
  intro j
  cases j using Fin.cases with
  | zero => exact head
  | succ k => exact tail k

theorem Reads.lift {ρ : α → Value} {xs : Inputs α n} {v : Args n}
    (h : Reads ρ xs v) (f x : Value) :
    Reads (add x (add f ρ)) (fun i => Expr.lift (xs i)) v := by
  intro i
  rw [liftEval]
  exact h i

def Correct (p : Code n) : Prop :=
  ∀ {α : Type} (ρ : α → Value) (xs : Inputs α n) (v : Args n) (y : Nat),
    Reads ρ xs v → run p v y → eval ρ (compile p xs) ⟶* num y

private theorem takeYes {ρ : Option (Option α) → Value}
    {t : Body α} (h : eval ρ t ⟶* num 0) (a b : Body α) :
    eval ρ (choose t a b) ⟶* eval ρ a := by
  have r := (((Red.refl checkZero).app h).app (.refl (eval ρ a))).app (.refl (eval ρ b))
  exact r.trans (Numerals.zeroRun (eval ρ a).property (eval ρ b).property)

private theorem takeNo {ρ : Option (Option α) → Value}
    {t : Body α} {i : Nat} (h : eval ρ t ⟶* num (i+1)) (a b : Body α) :
    eval ρ (choose t a b) ⟶* eval ρ b := by
  have r := (((Red.refl checkZero).app h).app (.refl (eval ρ a))).app (.refl (eval ρ b))
  exact r.trans (Numerals.posRun i (eval ρ a).property (eval ρ b).property)

theorem recnCorrect {b : Code n} {s : Code (n+2)}
    (ib : Correct b) (is : Correct s) : Correct (.recn b s) := by
  intro α ρ xs v y read r
  let ps := rest xs
  let vs := rest v
  let base := compile b (fun i => lift (ps i))
  let step := compile s (push previous (push callPrev (fun i => lift (ps i))))
  let body := choose arg base step
  let d := driver ρ body
  have params : Reads ρ ps vs := fun i => read i.succ
  have iter (i z : Nat)
      (h : Iterate (run b vs) (fun j u => run s (push j (push u vs))) i z) :
      d ·ₜ d ·ₜ num i ⟶* num z := by
    induction h with
    | start h =>
      let env := add (num 0) (add d ρ)
      have t : eval env arg ⟶* num 0 := .refl _
      exact (unfoldLoop ρ body (num 0)).trans ((takeYes t base step).trans
        (ib env _ _ _ (params.lift _ _) h))
    | @more i u z _ h ih =>
      let env := add (num (i+1)) (add d ρ)
      have t : eval env arg ⟶* num (i+1) := .refl _
      have prev : eval env previous ⟶* num i := Numerals.predRun i
      have call : eval env callPrev ⟶* num u := ((Red.refl (d ·ₜ d)).app prev).trans ih
      exact (unfoldLoop ρ body _).trans ((takeNo t base step).trans
        (is env _ _ _ (Reads.pushArg prev (Reads.pushArg call (params.lift _ _))) h))
  rw [run] at r
  rw [compile]
  exact ((Red.refl (d ·ₜ d)).app (read 0)).trans (iter _ _ r)

theorem muCorrect {f : Code (n+1)} (ih : Correct f) : Correct (.mu f) := by
  intro α ρ xs v y read r
  let t := compile f (push arg (fun i => lift (xs i)))
  let body := choose t arg callNext
  let d := driver ρ body
  have iter (i z : Nat) (h : Search (fun j => run f (push j v)) i z) :
      d ·ₜ d ·ₜ num i ⟶* num z := by
    induction h with
    | @stop i h =>
      let env := add (num i) (add d ρ)
      have a : eval env arg ⟶* num i := .refl _
      have b : eval env t ⟶* num 0 :=
        ih env _ _ _ (Reads.pushArg a (read.lift _ _)) h
      exact (unfoldLoop ρ body _).trans (takeYes b arg callNext)
    | @next i z w h _ k =>
      let env := add (num i) (add d ρ)
      have a : eval env arg ⟶* num i := .refl _
      have b : eval env t ⟶* num (w+1) :=
        ih env _ _ _ (Reads.pushArg a (read.lift _ _)) h
      have m : eval env callNext ⟶* num z :=
        ((Red.refl (d ·ₜ d)).app (show inc ·ₜ num i ⟶* num (i+1) from Numerals.succRun i)).trans k
      exact (unfoldLoop ρ body _).trans ((takeNo b arg callNext).trans m)
  rw [run] at r
  rw [compile]
  exact iter 0 y r

theorem correct (p : Code n) : Correct p := by
  induction p with
  | zero =>
    intro α ρ xs v y _ h
    rw [run] at h
    subst y
    rw [compile]; exact .refl _
  | succ =>
    intro α ρ xs v y h k
    rw [run] at k
    subst y
    rw [compile]
    exact ((Red.refl inc).app (h 0)).trans (Numerals.succRun _)
  | proj i =>
    intro α ρ xs v y h k
    rw [run] at k
    rw [compile,k]
    exact h i
  | comp f gs ih jh =>
    intro α ρ xs v y h k
    rw [run] at k
    obtain ⟨w,l,r⟩ := k
    rw [compile]
    exact ih ρ _ w y (fun i => jh i ρ xs v (w i) h (l i)) r
  | recn _ _ ih jh => exact recnCorrect ih jh
  | mu _ ih => exact muCorrect ih

/-! Bind all n input positions and supply their numerals in order. -/
def Nest : Nat → Type → Type
  | 0, α => α
  | m+1, α => Nest m (Option α)

def outer : (m : Nat) → {α : Type} → α → Nest m α
  | 0, _, a => a
  | m+1, _, a => outer m (some a)

def vars : (m : Nat) → (α : Type) → Fin m → Nest m α
  | 0, _ => Fin.elim0
  | m+1, α => push (outer m (none : Option α)) (vars m (Option α))

def env : (m : Nat) → {α : Type} → (α → Value) → Args m → Nest m α → Value
  | 0, _, ρ, _ => ρ
  | m+1, _, ρ, v => env m (add (num (v 0)) ρ) (rest v)

def bindN : (m : Nat) → {α : Type} → Expr (Nest m α) → Expr α
  | 0, _, e => e
  | m+1, _, e => abstract1 (bindN m (α := Option _) e)

def supply : (m : Nat) → Value → Args m → Value
  | 0, f, _ => f
  | m+1, f, v => supply m (f ·ₜ num (v 0)) (rest v)

theorem env_outer (ρ : α → Value) (v : Args n) (a : α) :
    env n ρ v (outer n a) = ρ a := by
  induction n generalizing α with
  | zero => rfl
  | succ m ih => rw [env,outer,ih]; rfl

theorem env_vars (ρ : α → Value) (v : Args n) (i : Fin n) :
    env n ρ v (vars n α i) = num (v i) := by
  induction n generalizing α with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero =>
      change env m (add (num (v 0)) ρ) (rest v) (outer m none) = _
      rw [env_outer]; rfl
    | succ j => exact ih (add (num (v 0)) ρ) (rest v) j

theorem supplyRed (v : Args n) {a b : Value} (h : a ⟶* b) :
    supply n a v ⟶* supply n b v := by
  induction n generalizing a b with
  | zero => exact h
  | succ m ih => exact ih (rest v) (h.app (.refl _))

theorem bindRun (ρ : α → Value) (e : Expr (Nest n α)) (v : Args n) :
    supply n (eval ρ (bindN n e)) v ⟶* eval (env n ρ v) e := by
  induction n generalizing α with
  | zero => exact .refl _
  | succ m ih =>
    rw [bindN,supply,env]
    exact (supplyRed (rest v) (abstractRun ρ _ _)).trans (ih _ e _)

def translated (p : Code n) : Value :=
  eval (α := Empty) Empty.elim
    (bindN n (compile p (fun i => param (vars n Empty i))))

theorem represents (p : Code n) (v : Args n) {y : Nat} (h : run p v y) :
    supply n (translated p) v ⟶* num y := by
  let xs := fun i => param (vars n Empty i)
  refine (bindRun (α := Empty) Empty.elim (compile p xs) v).trans
    (correct p _ xs v y ?_ h)
  intro i
  change env n Empty.elim v (vars n Empty i) ⟶* _
  rw [env_vars]
  exact .refl _

/-- Church representation in the direction used here. The same closed
program works for all inputs of the given arity. -/
theorem representTotal {f : Args n → Nat} (h : TotalRecursive f) :
    ∃ r : Value, ∀ x, supply n r x ⟶* num (f x) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨translated p, fun x => represents p x ((hp _ _).mpr rfl)⟩

def Unary (g : Nat → Nat) := TotalRecursive (n := 1) (fun v => g (v 0))

theorem unaryProgram {g} (h : Unary g) :
    ∃ r, Closed r ∧ ∀ e, Multi (app r (numeral e)) (numeral (g e)) := by
  obtain ⟨r,k⟩ := representTotal h
  exact ⟨r.val,r.property,fun e => k (fun _ => e)⟩

/-- Two template codes followed by the right and left data codes. -/
def OnPairs (H : Tm → Tm → Tm) :=
  TotalRecursive (n := 4) (fun v => output H (v 0) (v 1) (v 2) (v 3))

theorem pairProgram {H} (h : OnPairs H) : Diagonal.Computable H := by
  obtain ⟨r,k⟩ := representTotal h
  refine ⟨r.val,r.property,fun p q m n => ?_⟩
  exact k (push p (push q (push m (fun _ => n))))

end FrontierResearch.Recursive
