import FrontierResearch.PhasePath

/-! Local enumeration has an effective stopping point. Along a
parallel edge from a known cycle, one period times a finite ball
size bounds the first possible return of a periodic target. -/
namespace FrontierResearch.Phase
open Beta Strategy Cofinal Protect Tail Block
open Ray (Repeats stage develops)
variable {u v x y z : Tm} {k n : Nat}

theorem collision (l : List Tm) (f : Nat → Tm)
    (h : ∀ i, i ≤ l.length → f i ∈ l) :
    ∃ i j, i < j ∧ j ≤ l.length ∧ f i = f j := by
  generalize he : l.length = n
  induction n using Nat.strongRecOn generalizing l f with
  | ind n ih =>
    subst n
    have m := h 0 (Nat.zero_le _)
    by_cases dup : ∃ i, 0 < i ∧ i ≤ l.length ∧ f 0 = f i
    · obtain ⟨i,a,b,c⟩ := dup
      exact ⟨0,i,a,b,c⟩
    have len := List.length_erase_of_mem m
    have := List.length_pos_of_mem m
    have next : ∀ i, i ≤ (l.erase (f 0)).length → f (i+1) ∈ l.erase (f 0) := by
      intro i lt
      have e : f (i+1) ≠ f 0 := fun r => dup ⟨i+1,by omega,by omega,r.symm⟩
      exact (List.mem_erase_of_ne e).mpr (h _ (by omega))
    obtain ⟨i,j,a,b,c⟩ := ih _ (show (l.erase (f 0)).length < l.length by omega) _
      (fun i => f (i+1)) next rfl
    exact ⟨i+1,j+1,by omega,by omega,c⟩

theorem cancel (p : Periodic x) (i j : Nat) (e : stage x (i+j) = stage x i) :
    stage x j = x := by
  obtain ⟨k,r⟩ := p
  have l : i ≤ i*(k+1) := by rw [Nat.mul_succ]; omega
  obtain ⟨a,b⟩ := Nat.exists_eq_add_of_le l
  have f := congrArg (fun t => stage t a) e
  change stage (stage x (i+j)) a = stage (stage x i) a at f
  rw [← Ray.add,← Ray.add,← b,show i+j+a = i*(k+1)+j by omega,Ray.add x (i*(k+1)),
    back r] at f
  exact f

theorem bound (a : Period x k) (b : Periodic y) (e : Par x y) :
    ∃ j, j < (Ray.targets x).length * (k+1) ∧ Period y j := by
  have m (i : Nat) : stage y (i*(k+1)) ∈ Ray.targets x := by
    have h := Ray.tracks e (i*(k+1))
    rw [back a] at h
    exact Ray.finite h
  obtain ⟨i,j,l,r,h⟩ := collision (Ray.targets x) (fun i => stage y (i*(k+1))) (fun i _ => m i)
  have lt : i*(k+1) < j*(k+1) := Nat.mul_lt_mul_of_pos_right l (Nat.zero_lt_succ k)
  have le := Nat.mul_le_mul_right (k+1) r
  refine ⟨j*(k+1)-i*(k+1)-1,by omega,?_⟩
  unfold Period
  apply cancel b (i*(k+1))
  rw [show i*(k+1)+(j*(k+1)-i*(k+1)-1+1)=j*(k+1) by omega]
  exact h.symm

def neighbors (x : Tm) (p : Nat) : List Tm :=
  let l := Ray.targets x
  l.filter fun t => (List.range (l.length * (p+1))).any fun i => decide (stage t (i+1) = t)

theorem contains (a : Period x k) (b : Periodic y) (e : Par x y) : y ∈ neighbors x k := by
  obtain ⟨i,l,r⟩ := bound a b e
  exact List.mem_filter.mpr ⟨Ray.finite e,List.any_eq_true.mpr
    ⟨i,List.mem_range.mpr l,decide_eq_true r⟩⟩

theorem sound (m : y ∈ neighbors x k) : G.Red x y ∧ Periodic y := by
  obtain ⟨h,g⟩ := List.mem_filter.mp m
  obtain ⟨i,_,r⟩ := List.any_eq_true.mp g
  exact ⟨Protect.red G h,i,show stage y (i+1) = y from of_decide_eq_true r⟩

end FrontierResearch.Phase
