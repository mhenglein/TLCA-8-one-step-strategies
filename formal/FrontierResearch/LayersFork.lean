import FrontierResearch.LayersShift

/-! A fork of parallel paths with periodic endpoints yields two
independently selectable readings. After a common shift, the requested
endpoints are exact and the entire first axis segment is periodic. -/
namespace FrontierResearch.Layers
open Beta FrontierResearch.Layers.LT Block Cofinal Strategy Protect
open Tail (G)
open Ray (stage)
variable {w : Timed} {n : Nat} {x a b : Tm}

theorem point_separate (c : Bool) (p : depth n (takeBudget c w)) :
    point c (rep together w n) n = point c w n := by
  unfold point
  rw [← run_after (together_path c w n) p]

theorem two_readings (p : a ∈ Sphere.region x n) (q : b ∈ Sphere.region x n) :
    ∃ w : Timed, split w ∧ point true w n = stage a n ∧ point false w n = stage b n := by
  obtain ⟨t,h,e,v⟩ := budget p
  obtain ⟨u,j,f,z⟩ := budget q
  obtain ⟨w,rfl,rfl⟩ := pair (e.trans f.symm)
  exact ⟨rep together w n,separate h,(point_separate true h).trans v,
    (point_separate false j).trans z⟩

theorem point_same (w : Timed) (i : Nat) :
    Same G (point true w 0) (point true w i) := by
  induction i with
  | zero => exact refl G _
  | succ i ih =>
    exact tr G ih (down G (toPath (par_imp_multi (point_step true w i))))

theorem periodic_prefix (w : Timed) (h : Ray.Repeats (point true w 0)) (n : Nat) :
    ∃ r, ∀ k, r ≤ k → ∀ i, i ≤ n → Periodic (stage (point true w i) k) := by
  induction n with
  | zero =>
    obtain ⟨r,p⟩ := Phase.eventual h
    exact ⟨r, fun k l i hi => Nat.eq_zero_of_le_zero hi ▸ p k l⟩
  | succ n ih =>
    obtain ⟨r,p⟩ := ih
    obtain ⟨s,f⟩ := Phase.eventual (transfer (point_same w (n+1)) h)
    refine ⟨max r s,fun k l i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with e|e
    · rw [e]; exact f k (by omega)
    exact p k (by omega) i (by omega)

theorem return_both (pa : Periodic a) (pb : Periodic b) (n r : Nat) :
    ∃ k, r ≤ k ∧ stage (stage a n) k = a ∧ stage (stage b n) k = b := by
  obtain ⟨i,h⟩ := pa
  obtain ⟨j,g⟩ := pb
  let s := (n+r)*(i+1)*(j+1)
  have lo (a b : Nat) : a ≤ a*(b+1) := by rw [Nat.mul_succ]; omega
  have e : n+r ≤ s := Nat.le_trans (lo (n+r) i) (lo _ j)
  refine ⟨s-n,by omega,?_⟩
  rw [← Ray.add,← Ray.add,show n+(s-n) = s by omega]
  unfold s
  exact ⟨by rw [Nat.mul_right_comm]; exact Phase.back h _,Phase.back g _⟩

theorem fork (pa : Periodic a) (pb : Periodic b)
    (p : a ∈ Sphere.region x n) (q : b ∈ Sphere.region x n) :
    ∃ w : Timed, split w ∧ fresh w ∧ point true w n = a ∧ point false w n = b ∧
      ∀ i, i ≤ n → Periodic (point true w i) := by
  obtain ⟨w,d,h,g⟩ := two_readings p q
  have e : Same G a (point true w 0) := by
    have u := point_same w n
    rw [h] at u
    exact tr G (down G (Ray.develops a n)) (sym G u)
  obtain ⟨r,f⟩ := periodic_prefix w (transfer e pa.repeats) n
  obtain ⟨k,l,u,v⟩ := return_both pa pb n r
  refine ⟨shifted w k,split_shifted d k,fresh_reset _,?_,?_,fun i j => ?_⟩
  · rw [point_project,h,u]
  · rw [point_project,g,v]
  · rw [point_project]
    exact f k l i j

end FrontierResearch.Layers
