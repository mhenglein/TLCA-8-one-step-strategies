import FrontierResearch.PeakTerms

/-! Total size on the least period, and hence the mean when the
lengths agree. The comparison below is independent of the phase. -/
namespace FrontierResearch.Peak
open Beta Tm Strategy Cofinal Protect Tail Block Phase
open Ray (stage develops)
open Diagonal (size)
variable {t u v x y z : Tm} {k n : Nat}

def total (x : Tm) : Nat → Nat
  | 0 => 0
  | i+1 => total x i + size (stage x i)

theorem rotate (p : Period x k) (i : Nat) :
    total (stage x i) (k+1) = total x (k+1) := by
  have sum (t : Tm) (j : Nat) :
      total (star t) j + size t = total t j + size (stage t j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [total]
      have e : stage (star t) j = stage t (j+1) := by
        rw [Nat.add_comm, Ray.add]
        rfl
      rw [e]
      omega
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := sum (stage x i) (k+1)
    rw [show stage (stage x i) (k+1) = stage x i from Phase.shift p i] at h
    exact (Nat.add_right_cancel h).trans ih

def Least (x : Tm) (k : Nat) :=
  Period x k ∧ ∀ j ∈ List.range k, stage x (j+1) ≠ x

theorem Least.unique (p : Least x k) (q : Least x n) : k = n := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt fun a => p.2 _ (List.mem_range.mpr a) q.1
  exact Nat.le_of_not_gt fun a => q.2 _ (List.mem_range.mpr a) p.1

theorem Least.move (p : Least x k) (i : Nat) : Least (stage x i) k := by
  refine ⟨Phase.shift p.1 i,fun j m h => p.2 j m ?_⟩
  exact Phase.cancel ⟨k,p.1⟩ i _ ((Ray.add x i _).trans h)

def Cost (f : Nat → Nat → Prop) (x : Tm) :=
  ∃ k, Least x k ∧ f (total x (k+1)) (k+1)

variable {f : Nat → Nat → Prop}

theorem costStable : Stable (Cost f) := by
  rintro u v _ ⟨i,rfl⟩ ⟨k,p,h⟩
  exact ⟨_,p.move i,by rw [rotate p.1 i]; exact h⟩

theorem cost (p : Least x k) : Cost f x ↔ f (total x (k+1)) (k+1) := by
  constructor
  · rintro ⟨j,q,h⟩
    rw [p.unique q]
    exact h
  exact fun h => ⟨_,p,h⟩

/-- For disposable copies of a subterm, shift an arbitrary
parallel successor first. Only periodic successors need to return. -/
theorem afterCut {P : Tm → Prop} (s : Stable P)
    (h : ∀ v, Par x v → ∃ i, P (stage v i) → Around x (stage v i)) :
    Cut P x := by
  intro v a p g
  obtain ⟨i,t⟩ := h _ a
  have r : Around v (stage v i) := ⟨_,rfl⟩
  exact (t (s p r g)).trans (r.rev p)

end FrontierResearch.Peak
