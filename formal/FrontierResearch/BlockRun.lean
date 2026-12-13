import FrontierResearch.RayPair

/-! A finite consecutive block of accessible iterates can force a
meeting on a periodic sequence, without a known period at assignment. -/
namespace FrontierResearch.Block

def Run (P : Nat → Prop) (n : Nat) := ∃ a, ∀ i, a ≤ i → i < a+n → P i
def Jumps (P : Nat → Prop) :=
  ∀ i, P i → ∃ k, ∀ j, k ≤ j → j ≤ k+k → P (i+1+j)
def Cyclic (P : Nat → Prop) (p : Nat) := ∀ i, P (i+p) ↔ P i

variable {P Q : Nat → Prop} {n p : Nat}

theorem last (P : Nat → Prop) (b : Nat) (h : ∃ i, i < b ∧ P i) :
    ∃ i, i < b ∧ P i ∧ ∀ j, i < j → j < b → ¬ P j := by
  induction b with
  | zero => obtain ⟨i,l,_⟩ := h; omega
  | succ b ih =>
    by_cases e : P b
    · exact ⟨b,by omega,e,fun _ a m => by omega⟩
    obtain ⟨i,l,t⟩ := h
    have d : i ≠ b := fun m => e (m ▸ t)
    obtain ⟨j,r,u,v⟩ := ih ⟨i,by omega,t⟩
    refine ⟨j,by omega,u,fun k a c => ?_⟩
    by_cases f : k = b
    · exact f.symm ▸ e
    exact v _ a (by omega)

theorem raiseRun (a : Run P n) (b : Cyclic P p) (l : 0 < p)
    (e : ∃ i, Q i) (j : Jumps Q) (d : ∀ i, P i → ¬ Q i) : Run Q (n+1) := by
  obtain ⟨i,q⟩ := e
  have after (m : Nat) : ∃ u, m ≤ u ∧ ∀ k, u ≤ k → k < u+n → P k := by
    induction m with
    | zero => obtain ⟨u,h⟩ := a; exact ⟨u,Nat.zero_le _,h⟩
    | succ m ih =>
      obtain ⟨u,h,t⟩ := ih
      refine ⟨u+p,by omega,fun k v w => ?_⟩
      rw [← Nat.sub_add_cancel (show p ≤ k by omega),b]
      exact t _ (by omega) (by omega)
  obtain ⟨u,h,t⟩ := after (i+1)
  obtain ⟨v,r,s,g⟩ := last Q u ⟨i,h,q⟩
  obtain ⟨k,m⟩ := j v s
  have bound : u+n ≤ v+1+k := by
    have y := m k (Nat.le_refl _) (by omega)
    by_cases c : v+1+k < u
    · exact (g _ (by omega) c y).elim
    apply Classical.byContradiction
    intro o
    exact d _ (t (v+1+k) (by omega) (by omega)) y
  refine ⟨v+1+k,fun z a b => ?_⟩
  rw [← Nat.add_sub_of_le (show v+1 ≤ z by omega)]
  exact m _ (by omega) (by omega)

theorem meet (a : Cyclic P p) (b : Cyclic Q p) (l : 0 < p)
    (u : ∃ i, P i) (v : ∃ i, Q i) (j : Jumps P) (k : Jumps Q) :
    ∃ i, P i ∧ Q i := by
  apply Classical.byContradiction
  intro f
  have d : ∀ i, P i → ¬ Q i := fun i h g => f ⟨i,h,g⟩
  have r (n) : Run P n ∧ Run Q n := by
    induction n with
    | zero => exact ⟨⟨0,fun _ _ _ => by omega⟩,⟨0,fun _ _ _ => by omega⟩⟩
    | succ n ih =>
      exact ⟨raiseRun ih.2 b l u j (fun _ x y => d _ y x),raiseRun ih.1 a l v k d⟩
  obtain ⟨i,h⟩ := (r p).1
  have someQ (m) : ∃ z, m ≤ z ∧ Q z := by
    induction m with
    | zero => obtain ⟨w,t⟩ := v; exact ⟨w,Nat.zero_le _,t⟩
    | succ m ih =>
      obtain ⟨w,t,g⟩ := ih
      exact ⟨w+p,by omega,(b w).mpr g⟩
  obtain ⟨w,t,g⟩ := someQ i
  have ex (z) (iz : i ≤ z) (q : Q z) : False := by
    induction z using Nat.strongRecOn with
    | ind z ih =>
      by_cases m : z < i+p
      · exact d z (h z iz m) q
      have hh := (b (z-p)).mp (by rwa [Nat.sub_add_cancel (show p ≤ z by omega)])
      exact ih (z-p) (by omega) (by omega) hh
  exact ex w t g

end FrontierResearch.Block
