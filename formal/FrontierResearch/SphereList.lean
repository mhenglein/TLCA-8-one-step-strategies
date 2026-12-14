import FrontierResearch.BoundaryExamples

/-! Exact parallel balls about one periodic term. The period argument k encodes k+1. -/
namespace FrontierResearch.Sphere
open Beta Cofinal Strategy Protect Block Ends
open Tail (G)
open Ray (stage)
open Boundary (image inImage)
variable {x y t u v s : Tm} {n m k : Nat}

def region (x : Tm) (n : Nat) := System.iterate image [x] n

theorem step : t ∈ region x (n+1) ↔ ∃ u ∈ region x n, Par u t := inImage

theorem grow (h : n ≤ m) : region x n ⊆ region x m := by
  induction h with
  | refl => exact List.Subset.refl _
  | step _ ih => exact fun _ i => step.mpr ⟨_,ih i,par_refl _⟩

theorem center (x : Tm) (n : Nat) : x ∈ region x n :=
  grow (Nat.zero_le n) (List.mem_singleton.mpr rfl)

theorem reduct (a : t ∈ region x n) : G.Red x t := by
  induction n generalizing t with
  | zero => cases List.mem_singleton.mp a; exact .nil _
  | succ n ih =>
    obtain ⟨_,i,e⟩ := step.mp a
    exact (ih i).trans (toPath (par_imp_multi e))

theorem inside (r : G.Red x t) : ∃ n, t ∈ region x n := by
  suffices ∀ u, G.Red u t → ∀ n, u ∈ region x n → ∃ m, t ∈ region x m from
    this _ r 0 (center _ _)
  clear r
  intro u p
  induction p with
  | nil => exact fun n h => ⟨n,h⟩
  | cons e _ ih => exact fun n h => ih (n+1) (step.mpr ⟨_,h,step_imp_par (Ray.single e)⟩)

theorem absorb (x : Tm) (l : List Tm) :
    ∃ n, ∀ t ∈ l, G.Red x t → t ∈ region x n := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons t l ih =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨m,f⟩ : ∃ m, G.Red x t → t ∈ region x m := by
      by_cases p : G.Red x t
      · obtain ⟨m,i⟩ := inside p
        exact ⟨m,fun _ => i⟩
      exact ⟨0,fun r => (p r).elim⟩
    refine ⟨max m n,fun u i r => ?_⟩
    rcases List.mem_cons.mp i with rfl|j
    · exact grow (Nat.le_max_left _ _) (f r)
    · exact grow (Nat.le_max_right _ _) (h u j r)

theorem track (i : t ∈ region x n) (j : Nat) : stage t j ∈ region (stage x j) n := by
  induction n generalizing t with
  | zero => cases List.mem_singleton.mp i; exact center _ _
  | succ n ih =>
    obtain ⟨u,a,e⟩ := step.mp i
    exact step.mpr ⟨_,ih a,Ray.tracks e j⟩

theorem bound (p : Period x k) (a : t ∈ region x n) (q : Periodic t) :
    ∃ j, j < (region x n).length * (k+1) ∧ Period t j := by
  have h (i : Nat) : stage t (i*(k+1)) ∈ region x n := by
    simpa only [Phase.back p] using track a (i*(k+1))
  obtain ⟨i,j,f,b,e⟩ := Phase.collision _ _ (fun i _ => h i)
  have lt : i*(k+1) < j*(k+1) := Nat.mul_lt_mul_of_pos_right f (Nat.zero_lt_succ k)
  have := Nat.mul_le_mul_right (k+1) b
  refine ⟨j*(k+1)-i*(k+1)-1,by omega,?_⟩
  unfold Period
  apply Phase.cancel q (i*(k+1))
  rw [show i*(k+1)+(j*(k+1)-i*(k+1)-1+1)=j*(k+1) by omega]
  exact e.symm

def layer (x : Tm) (k n : Nat) : List Tm :=
  let b := region x (n+1)
  b.filter fun t => !(decide (t ∈ region x n)) &&
    (List.range (b.length * (k+1))).any fun j => decide (stage t (j+1) = t)

theorem exactLayer (p : Period x k) :
    t ∈ layer x k n ↔ t ∈ region x (n+1) ∧ t ∉ region x n ∧ Periodic t := by
  simp only [layer,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨i,f,j,_,q⟩
    exact ⟨i,f,j,q⟩
  · rintro ⟨i,f,q⟩
    exact ⟨i,f,bound p i q⟩

end FrontierResearch.Sphere
