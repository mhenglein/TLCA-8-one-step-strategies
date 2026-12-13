import FrontierResearch.PhaseNeighbors

/-! Computable finite sets containing all endpoints of n parallel
steps. Each includes its center, and every member is a reduct. -/
namespace FrontierResearch.Phase
open Beta Strategy Cofinal Protect Tail Block
open Ray (Repeats stage develops)
variable {u v x y z : Tm} {k n : Nat}
open Ray (targets)
open Eff

def wave (x : Tm) : Nat → List Tm
  | 0 => [x]
  | n+1 => (wave x n).flatMap targets

theorem center (x n) : x ∈ wave x n := by
  induction n with
  | zero => exact .head _
  | succ n ih =>
    exact List.mem_flatMap.mpr ⟨x,ih,Ray.finite (par_refl x)⟩

theorem grow (l : k ≤ n) : wave x k ⊆ wave x n := by
  induction l with
  | refl => exact List.Subset.refl _
  | step _ ih => exact fun _ h => List.mem_flatMap.mpr ⟨_,ih h,Ray.finite (par_refl _)⟩

theorem below (h : y ∈ wave x n) : G.Red x y := by
  induction n generalizing y with
  | zero => exact List.mem_singleton.mp h ▸ Path.nil _
  | succ n ih =>
    obtain ⟨a,h,e⟩ := List.mem_flatMap.mp h
    exact (ih h).trans (Protect.red G e)

theorem before (e : Par x y) (m : z ∈ wave y n) : z ∈ wave x (n+1) := by
  induction n generalizing z with
  | zero =>
    rw [List.mem_singleton.mp m]
    exact List.mem_flatMap.mpr ⟨x,center _ _,Ray.finite e⟩
  | succ n ih =>
    obtain ⟨u,h,r⟩ := List.mem_flatMap.mp m
    exact List.mem_flatMap.mpr ⟨_,ih h,r⟩

theorem Short.member (p : Short n x y) : y ∈ wave x n := by
  induction p with
  | nil => exact center _ _
  | cons e _ ih => exact before e.2.2 ih

theorem waveCode {δ : Type} {a n : δ → Nat} {u : δ → Tm} (hu : C a u) (hn : C a n) :
    C a (fun i => wave (u i) (n i)) := by
  refine C.iter (fun i => wave (u i)) (hu.cons (C.const _ [])) ?_ hn
  let A (z : δ × Nat) := TreeCode.pair (a z.1) (TreeCode.pair z.2 (code (wave (u z.1) z.2)))
  have h : C A (fun z => wave (u z.1) z.2) := C.right.rebase C.right
  have t := C.arg A Tm
  exact h.flatMap (g := fun _ => targets) (ballCode G dev t t.tmSize)

def Around (x y : Tm) := ∃ i, stage x i = y

theorem Around.trans (a : Around x y) (b : Around y z) : Around x z := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  exact ⟨i+j,Ray.add _ _ _⟩

theorem Around.rev (h : Around x y) (p : Periodic x) : Around y x := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨k,e⟩ := p
  have l : i ≤ i*(k+1) := by rw [Nat.mul_succ]; omega
  obtain ⟨j,q⟩ := Nat.exists_eq_add_of_le l
  exact ⟨j,by rw [← Ray.add,← q,back e]⟩

theorem Around.move (a : Around x y) (i) : Around x (stage y i) :=
  a.trans ⟨i,rfl⟩

end FrontierResearch.Phase
