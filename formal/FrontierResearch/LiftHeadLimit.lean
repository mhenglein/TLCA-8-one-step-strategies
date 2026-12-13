import FrontierResearch.LiftHeadPath

/-! For finitely many given starting points, only a bounded prefix
of each nonrepeating weak head path can still lead to a finite list. -/
namespace FrontierResearch.LiftHead
open Count
open Beta Tm Cofinal Strategy
variable {x y z u v w a b t : Tm}
open Protect Block Ends
open Tail (G)
open Ray (stage develops targets)
variable {l : List Tm}

variable {n m : Nat}

theorem suffix (h : Miss l x) (r : Path Head x y) : Miss l y :=
  fun _ a p => h _ a (r.trans p)

theorem limit (f : Drifts x) (l : List Tm) :
    ∃ n, ∀ m y, n ≤ m → Walk m x y → Miss l y := by
  obtain ⟨u,p,h⟩ := f l
  clear f
  induction p with
  | nil => exact ⟨0,fun _ _ _ r => suffix h r.path⟩
  | cons e _ ih =>
    obtain ⟨n,g⟩ := ih h
    refine ⟨n+1,fun m y a r => ?_⟩
    cases r with
    | nil => omega
    | cons j w =>
      cases e.unique j
      exact g _ _ (by omega) w

theorem limitList (k : List Tm) (f : ∀ t ∈ k, Drifts t) (l : List Tm) :
    ∃ n, ∀ t ∈ k, ∀ m y, n ≤ m → Walk m t y → Miss l y := by
  induction k with
  | nil => exact ⟨0,by simp⟩
  | cons t k ih =>
    obtain ⟨n,a⟩ := limit (f t (.head _)) l
    obtain ⟨m,b⟩ := ih fun u e => f u (.tail _ e)
    refine ⟨n+m,fun u i j z g w => ?_⟩
    rcases List.mem_cons.mp i with rfl|e
    · exact a _ _ (by omega) w
    exact b _ e _ _ (by omega) w

theorem prior (f : Drifts x) (l : List Tm) :
    ∃ k : List Tm, ∀ z, Path Head x z → ¬ Miss l z → z ∈ k := by
  obtain ⟨y,p,h⟩ := f l
  obtain ⟨k,i,g⟩ := trail p
  refine ⟨k,fun z r b => ?_⟩
  have a : z ∈ k ∨ Miss l z := by
    apply r.snocInd (motive := fun t => t ∈ k ∨ Miss l t) (.inl i)
    rintro u v _ (m|m) e
    · rcases g _ m _ e with j|rfl
      · exact .inl j
      exact .inr (suffix h (.one e))
    exact .inr (suffix m (.one e))
  exact a.resolve_right b

theorem witness (f : Drifts x) : ∃ y, Head x y := by
  obtain ⟨y,r,g⟩ := f [x]
  cases r with
  | nil => exact (g _ (.head _) (.nil _)).elim
  | cons e _ => exact ⟨_,e⟩

theorem hitOnLift (p : Watched z x y) (a : ¬ Miss l x) (b : Miss l y) :
    ∃ u ∈ l, G.Red x u ∧ Shadow z u := by
  induction p with
  | nil => exact (a b).elim
  | @cons u v _ e _ ih =>
    by_cases h : u ∈ l
    · exact ⟨_,h,.nil _,e.2⟩
    have j : ¬ Miss l v := by
      intro k
      apply a
      intro w m r
      cases r with
      | nil => exact h m
      | cons i q =>
        cases e.1.unique i
        exact k _ m q
    obtain ⟨t,m,r,g⟩ := ih j b
    exact ⟨_,m,.cons (Ray.edge e.1.step) r,g⟩

end FrontierResearch.LiftHead
