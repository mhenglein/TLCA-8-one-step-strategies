import FrontierResearch.ReturnHeadTest

/-! Syntax size bounds for avoiding a finite list. All sizes count nodes, not indices. -/
namespace FrontierResearch.Context
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open LiftHead (Walk)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j : Nat} {l : List Tm}

theorem positive (x : Tm) : 0 < size x := by
  cases x <;> simp [size]

theorem grows (σ : Nat → Tm) (x) : size x ≤ size (subst σ x) := by
  induction x generalizing σ with
  | var i => exact positive (σ i)
  | lam b ih => exact Nat.succ_le_succ (ih _)
  | app _ _ ih jh => exact Nat.succ_le_succ (Nat.add_le_add (ih _) (jh _))

theorem sizeRen (r : Nat → Nat) (x) : size (ren r x) = size x := by
  induction x generalizing r with
  | var => rfl
  | lam b ih => rw [ren,size,size,ih]
  | app _ _ ih jh => rw [ren,size,size,ih,jh]

def terms (k : Nat) : Nat → List Tm
  | 0 => []
  | n+1 => (List.range k).map var ++ (terms (k+1) n).map lam ++
      Root.Box (terms k n) (terms k n)

theorem bounded (h : ClosedAt k x) (p : size x ≤ n) : x ∈ terms k n := by
  induction n generalizing x k with
  | zero => have := positive x; omega
  | succ n ih =>
    rw [terms,List.mem_append,List.mem_append]
    cases x with
    | var i => exact .inl (.inl (List.mem_map.mpr ⟨_,List.mem_range.mpr h,rfl⟩))
    | lam b => exact .inl (.inr (List.mem_map.mpr ⟨b,ih h (Nat.le_of_succ_le_succ p),rfl⟩))
    | app f a =>
      rw [size] at p
      exact .inr (Root.box (ih h.1 (by omega)) (ih h.2 (by omega)))

theorem limit (l : List Tm) : ∃ n, ∀ u ∈ l, size u < n := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x l ih =>
    obtain ⟨m,b⟩ := ih
    refine ⟨m+size x+1,fun u h => ?_⟩
    rcases List.mem_cons.mp h with rfl|e
    · omega
    have := b _ e
    omega

def Tall (n : Nat) (x : Tm) := ∀ y, Path Head x y → n ≤ size y

theorem Tall.self (h : Tall n x) : n ≤ size x := h _ (.nil _)

theorem Tall.later (h : Tall n x) (r : Path Head x y) : Tall n y :=
  fun _ e => h _ (r.trans e)

abbrev High (n : Nat) := Path (fun x y => G.Edge x y ∧ n ≤ size x)

theorem High.avoid (p : High n x y) (h : ∀ u ∈ l, size u < n) : Avoid l x y :=
  p.map fun _ _ e => ⟨e.1,fun a => Nat.not_lt_of_le e.2 (h _ a)⟩

theorem Tall.path (h : Tall n x) (r : Path Head x y) : High n x y := by
  induction r with
  | nil => exact .nil _
  | cons e _ ih => exact .cons ⟨Ray.edge e.step,h.self⟩ (ih (h.later (.one e)))

theorem High.mapSize (p : High n x y) (F : Tm → Tm)
    (e : ∀ {a b}, Step a b → Step (F a) (F b)) (s : ∀ a, size a ≤ size (F a)) :
    High n (F x) (F y) := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih => exact .cons ⟨Ray.edge (e (Ray.single h.1)),Nat.le_trans h.2 (s _)⟩ ih

end FrontierResearch.Context
