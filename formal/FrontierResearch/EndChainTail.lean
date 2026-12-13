import FrontierResearch.EndChain

/-! The periodic graph is a ray with loops. Removing finitely many
ordinary terms still permits directed travel in both directions on a
tail, even though the upward route can pass through transient terms. -/
namespace FrontierResearch.Ends.Chain
open Beta Tm Strategy Cofinal Protect Block
open Tail (G)
open Ray (stage chain shrink)
open Clock (I)
local infixl:70 " ⬝ " => Tm.app
variable {x y t : Tm} {n j : Nat}
open Diagonal (size)

theorem up (n : Nat) : Step (point n) (middle n) ∧ Step (middle n) (point (n+1)) :=
  ⟨.root _ _,.appLeft (.root _ _)⟩

theorem downOne (n : Nat) : Step (point (n+1)) (point n) := .appRight (descend (n+1))

theorem adjacent (n : Nat) : Par (point n) (point (n+1)) := by
  have r : Par seed gate := .beta (par_refl _) (par_refl _)
  exact .beta (.app r (par_refl (var 0 ⬝ I))) (par_refl (chain (n+1)))

theorem edges : Par (point n) (point j) ↔ n ≤ j+1 ∧ j ≤ n+1 := by
  constructor
  · intro e
    obtain ⟨i,h,f⟩ := neighbor ⟨0,fixed _⟩ e
    rwa [distinct h]
  intro h
  rcases (show j = n ∨ j = n+1 ∨ n = j+1 by omega) with rfl|rfl|rfl
  · exact par_refl _
  · exact adjacent _
  exact step_imp_par (downOne _)

theorem member (n : Nat) : Same G (point 0) (point n) ∧ Periodic (point n) :=
  ⟨sym G (down G (toPath (infiniteCore.2 n).2)),0,fixed n⟩

theorem cutoff (l : List Tm) :
    ∃ k, ∀ i, k ≤ i → point i ∉ l ∧ middle i ∉ l := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons t l ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k+size t+1,fun i m => ?_⟩
    obtain ⟨a,b⟩ := h i (by omega)
    constructor
    · intro e
      have g := congrArg size ((List.mem_cons.mp e).resolve_right a)
      simp only [point,size,Ray.count] at g
      omega
    intro e
    have g := congrArg size ((List.mem_cons.mp e).resolve_right b)
    simp only [middle,size,Ray.count] at g
    omega

theorem tail (l : List Tm) : ∃ k, ∀ i j, k ≤ i → k ≤ j → Avoid l (point i) (point j) := by
  obtain ⟨k,h⟩ := cutoff l
  have both {i j : Nat} (s : k ≤ i) (m : i ≤ j) :
      Avoid l (point i) (point j) ∧ Avoid l (point j) (point i) := by
    induction m with
    | refl => exact ⟨.nil _,.nil _⟩
    | @step j le ih =>
      obtain ⟨a,b⟩ := h j (Nat.le_trans s le)
      exact ⟨ih.1.trans (.cons ⟨Ray.edge (up j).1,a⟩ (.one ⟨Ray.edge (up j).2,b⟩)),
        .cons ⟨Ray.edge (downOne j),(h (j+1) (Nat.le_trans s (Nat.le.step le))).1⟩ ih.2⟩
  exact ⟨k,fun i j a b => (Nat.le_total i j).elim
    (fun e => (both a e).1) (fun e => (both b e).2)⟩

theorem infinite : Infinite (point 0) := by
  intro l
  obtain ⟨k,h⟩ := cutoff l
  exact ⟨point k,(member k).1,(member k).2,(h k (Nat.le_refl _)).1⟩

theorem condition (e : Same G (point 0) x) : EscapeAt x := by
  intro l
  obtain ⟨n,h⟩ := tail l
  obtain ⟨m,g⟩ := cutoff l
  let s := point (n+m)
  refine ⟨s,tr G (sym G e) (member _).1,(member _).2,(g _ (by omega)).1,
    (List.range n).map point,fun t r i d => ?_⟩
  obtain ⟨j,rfl⟩ := classify (tr G e i) d
  exact h _ _ (by omega) (Nat.le_of_not_gt fun b =>
    r (List.mem_map.mpr ⟨j,List.mem_range.mpr b,rfl⟩))

end FrontierResearch.Ends.Chain
