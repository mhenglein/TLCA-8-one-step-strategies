import FrontierResearch.PhaseExamples

/-! Test whether a path through cycles can stay below the larger
of its endpoint heights. A cut can be certified by testing one phase
of a cycle, provided the property is invariant along a cycle. -/
namespace FrontierResearch.Peak
open Beta Tm Strategy Cofinal Protect Tail Block Phase
open Ray (stage develops)
open Diagonal (size)
variable {t u v x y z : Tm} {k n : Nat}

def Small (n : Nat) (x : Tm) := ∃ i, size (stage x i) ≤ n
def Bounded (n : Nat) (x : Tm) := ∀ i, size (stage x i) ≤ n
def Stable (P : Tm → Prop) := ∀ {u v}, Periodic u → Around u v → P u → P v

theorem smallStable : Stable (Small n) := by
  rintro u v p a ⟨i,h⟩
  obtain ⟨j,e⟩ := (a.rev p).move i
  exact ⟨j,by rw [e]; exact h⟩

theorem boundedStable : Stable (Bounded n) := by
  intro u v _ a h i
  obtain ⟨j,e⟩ := a.move i
  rw [← e]
  exact h j

variable {P : Tm → Prop}

def Cut (P : Tm → Prop) (x : Tm) := ∀ y, Par x y → Periodic y → P y → Around x y

theorem Cut.edge (c : Cut P x) (p : Periodic x) (s : Stable P)
    (m : Around x u) (e : Adj u v) (l : P v) : Around x v := by
  obtain ⟨j,r⟩ := m.rev p
  have h := (e.track j).2.2
  rw [r] at h
  have a : Around v (stage v j) := ⟨j,rfl⟩
  exact (c _ h (e.track j).2.1 (s e.2.1 a l)).trans (a.rev e.2.1)

def Via (P : Tm → Prop) (x y : Tm) :=
  ∃ u v, Around x u ∧ Around y v ∧ Path (fun a b => Adj a b ∧ P b) u v

theorem Cut.separates (c : Cut P x) (s : Stable P)
    (a : Periodic x) (b : Periodic y) (d : ¬ Around x y) : ¬ Via P x y := by
  rintro ⟨u,v,i,j,h⟩
  apply d
  refine Around.trans ?_ (j.rev b)
  clear j
  induction h with
  | nil => exact i
  | cons e _ ih => exact ih (c.edge a s i e.1 e.2)

def Failure (P : Tm → Prop) :=
  ∃ x y, Periodic x ∧ Periodic y ∧ P x ∧ P y ∧ Converts x y ∧ ¬ Via P x y

theorem neverSmall (p : Period x k)
    (a : ∀ i ∈ List.range (k+1), n < size (stage x i)) : ¬ Small n x := by
  rintro ⟨i,h⟩
  obtain ⟨j,m,e⟩ := hit p i
  exact Nat.not_le_of_gt (a _ m) (e ▸ h)

theorem allBounded (p : Period x k)
    (a : ∀ i ∈ List.range (k+1), size (stage x i) ≤ n) : Bounded n x := by
  intro i
  obtain ⟨j,m,e⟩ := hit p i
  rw [e]
  exact a _ m

theorem outside (p : Period x k)
    (a : ∀ i ∈ List.range (k+1), size (stage x i) ≠ size y) : ¬ Around x y := by
  rintro ⟨i,rfl⟩
  obtain ⟨j,m,e⟩ := hit p i
  exact a _ m (congrArg size e.symm)

end FrontierResearch.Peak
