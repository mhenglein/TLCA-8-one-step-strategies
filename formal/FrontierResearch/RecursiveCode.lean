/-!
Kleene's schemes on natural numbers. This module has no lambda calculus
dependency. Arguments are indexed from the left. Primitive recursion takes
the counter first, and the step takes the counter and previous result first.
-/
namespace FrontierResearch.Recursive

abbrev Args (n : Nat) := Fin n → Nat

inductive Code : Nat → Type where
  | zero {n} : Code n
  | succ : Code 1
  | proj {n} (i : Fin n) : Code n
  | comp {n k} (f : Code k) (gs : Fin k → Code n) : Code n
  | recn {n} (base : Code n) (step : Code (n+2)) : Code (n+1)
  | mu {n} (test : Code (n+1)) : Code n

variable {n k : Nat} {α : Type}

def push (x : α) (xs : Fin n → α) : Fin (n+1) → α := Fin.cases x xs
def rest (xs : Fin (n+1) → α) : Fin n → α := fun i => xs i.succ

inductive Iterate (base : Nat → Prop) (step : Nat → Nat → Nat → Prop) :
    Nat → Nat → Prop where
  | start {v} : base v → Iterate base step 0 v
  | more {i u v} : Iterate base step i u → step i u v → Iterate base step (i+1) v

/-- Search is sequential. Advancing past j requires a defined, positive
answer at j. There is no rule for skipping an undefined computation. -/
inductive Search (test : Nat → Nat → Prop) : Nat → Nat → Prop where
  | stop {i} : test i 0 → Search test i i
  | next {i y v} : test i (v+1) → Search test (i+1) y → Search test i y

def run : {n : Nat} → Code n → Args n → Nat → Prop
  | _, .zero, _, y => y = 0
  | _, .succ, x, y => y = x 0 + 1
  | _, .proj i, x, y => y = x i
  | _, .comp f gs, x, y => ∃ v, (∀ i, run (gs i) x (v i)) ∧ run f v y
  | _, .recn b s, x, y =>
      Iterate (run b (rest x)) (fun i u => run s (push i (push u (rest x)))) (x 0) y
  | _, .mu f, x, y => Search (fun j => run f (push j x)) 0 y

/-- A single finite program has exactly the graph of the total function f. -/
def TotalRecursive (f : Args n → Nat) : Prop :=
  ∃ p : Code n, ∀ x y, run p x y ↔ y = f x

/-- The rules for search implement the least-defined-zero convention.
Every earlier computation must have returned a positive number. -/
theorem search_iff {t : Nat → Nat → Prop} {i y : Nat} :
    Search t i y ↔ i ≤ y ∧ t y 0 ∧ ∀ j, i ≤ j → j < y → ∃ v, t j (v+1) := by
  constructor
  · intro h
    induction h with
    | stop h => exact ⟨Nat.le_refl _,h,fun _ _ _ => by omega⟩
    | @next i y v h _ ih =>
      refine ⟨by omega,ih.2.1,?_⟩
      intro j l r
      by_cases e : i = j
      · subst j; exact ⟨v,h⟩
      · exact ih.2.2 j (by omega) r
  · rintro ⟨le,zero,pos⟩
    generalize h : y - i = n
    induction n generalizing i with
    | zero =>
      have : i = y := by omega
      subst i; exact .stop zero
    | succ n ih =>
      obtain ⟨v,p⟩ := pos i (Nat.le_refl i) (by omega)
      exact .next p (ih (i := i+1) (by omega)
        (fun j l => pos j (by omega)) (by omega))

theorem search_unique {t : Nat → Nat → Prop}
    (det : ∀ i u v, t i u → t i v → u = v) {i u v} (a : Search t i u)
    (b : Search t i v) : u = v := by
  induction a with
  | stop z =>
    cases b with
    | stop => rfl
    | next s _ => cases det _ _ _ z s
  | next s _ ih =>
    cases b with
    | stop z => cases det _ _ _ z s
    | next _ k => exact ih k

theorem iterate_unique {b : Nat → Prop} {s : Nat → Nat → Nat → Prop}
    (init : ∀ u v, b u → b v → u = v)
    (step : ∀ i w u v, s i w u → s i w v → u = v) {i u v}
    (p : Iterate b s i u) (q : Iterate b s i v) : u = v := by
  induction p generalizing v with
  | start k => cases q with | start l => exact init _ _ k l
  | more _ h ih =>
    cases q with
    | more m l => cases ih m; exact step _ _ _ _ h l

theorem deterministic (p : Code n) (x : Args n) (u v : Nat)
    (a : run p x u) (b : run p x v) : u = v := by
  induction p generalizing u v with
  | zero | succ | proj => simp only [run] at a b; exact a.trans b.symm
  | comp f gs ih jh =>
    rw [run] at a b
    obtain ⟨w,h,r⟩ := a
    obtain ⟨z,k,t⟩ := b
    have eq : w = z := funext fun i => jh i x _ _ (h i) (k i)
    subst z
    exact ih _ _ _ r t
  | recn base step ih jh =>
    rw [run] at a b
    exact iterate_unique (ih _) (fun _ _ => jh _) a b
  | mu f ih =>
    rw [run] at a b
    exact search_unique (fun _ => ih _) a b

theorem totalOfRun {f : Args n → Nat} (p : Code n)
    (h : ∀ x, run p x (f x)) : TotalRecursive f :=
  ⟨p,fun x y => ⟨fun r => deterministic p x y _ r (h x),fun e => e.symm ▸ h x⟩⟩

def constant (n : Nat) : Nat → Code n
  | 0 => .zero
  | k+1 => .comp .succ (fun _ => constant n k)

theorem constantRun (k : Nat) (x : Args n) : run (constant n k) x k := by
  induction k with
  | zero => rw [constant,run]
  | succ k ih =>
    rw [constant,run]
    exact ⟨fun _ => k,fun _ => ih,by rw [run]⟩

theorem totalConstant (n k : Nat) : TotalRecursive (n := n) (fun _ => k) :=
  totalOfRun (constant n k) (constantRun k)

/-- The step reads the previous answer in slot 1. Slot 0 is the counter. -/
def plus : Code 2 := .recn (.proj 0) (.comp .succ (fun _ => .proj 1))

theorem plusRun (x : Args 2) : run plus x (x 1 + x 0) := by
  rw [plus,run]
  generalize x 0 = k
  induction k with
  | zero => apply Iterate.start; rw [run]; rfl
  | succ i ih =>
    apply Iterate.more ih
    rw [run]
    exact ⟨fun _ => x 1 + i,fun _ => by rw [run]; rfl,by rw [run]; rfl⟩

end FrontierResearch.Recursive
