import FrontierResearch.CountAvoid

/-! Travel between weak head paths outside any finite forbidden set.
The target must eventually avoid every finite list. A single source
step may project to zero target steps. -/
namespace FrontierResearch.Count
open Beta Tm Cofinal Strategy
variable {x y z u v w a b t : Tm}
open Protect Block Ends
open Tail (G)
open Ray (stage develops targets)
variable {l : List Tm}

def Drifts (x : Tm) := ∀ l : List Tm, ∃ u, Path Head x u ∧ Miss l u

def Transfer (l : List Tm) (x y : Tm) := ∀ z, Path Head y z →
  ∃ u, Path Head x u ∧ ∀ v, Path Head u v → ∃ w, Path Head z w ∧ Avoid l v w

theorem residual (s : Head x u) (p : Par x y) :
    ∃ v, Path Head y v ∧ Par u v := by
  induction s generalizing y with
  | root =>
    cases p with
    | app f a =>
      cases f with
      | lam b =>
        refine ⟨_,.one (.root _ _),Par.sub b (σ := betaSub _) (τ := betaSub _) ?_⟩
        intro i
        cases i with
        | zero => exact a
        | succ => exact .var _
    | beta b a =>
      refine ⟨_,.nil _,Par.sub b (σ := betaSub _) (τ := betaSub _) ?_⟩
      intro i
      cases i with
      | zero => exact a
      | succ => exact .var _
  | left s ih =>
    cases p with
    | app f a =>
      obtain ⟨v,h,k⟩ := ih f
      refine ⟨_,?_,.app k a⟩
      clear f
      induction h with
      | nil => exact .nil _
      | cons e _ j => exact .cons (.left e) (j k)
    | beta => cases s

theorem projectHead (s : Path Head x u) (p : Par x y) :
    ∃ v, Path Head y v ∧ Par u v := by
  induction s generalizing y with
  | nil => exact ⟨_,.nil _,p⟩
  | cons e _ ih =>
    obtain ⟨_,r,q⟩ := residual e p
    obtain ⟨_,t,g⟩ := ih q
    exact ⟨_,r.trans t,g⟩

theorem line (p : Par x y) (f : Drifts y) (l : List Tm) (r : Path Head y z) :
    ∃ u, Path Head x u ∧ ∀ v, Path Head u v →
      ∃ w, Path Head z w ∧ Par v w ∧ w ∉ l.flatMap targets := by
  obtain ⟨w,h,g⟩ := f (l.flatMap targets)
  have cmp {a b c} (s : Path Head a b) (t : Path Head a c) :
      Path Head b c ∨ Path Head c b := by
    induction s with
    | nil => exact .inl t
    | cons e j ih =>
      cases t with
      | nil => exact .inr (.cons e j)
      | cons k t =>
        cases Head.unique e k
        exact ih t
  have both : ∃ a, Path Head y a ∧ Path Head z a ∧ Path Head w a := by
    rcases cmp r h with b|b
    · exact ⟨w,h,b,.nil _⟩
    exact ⟨z,r,.nil _,b⟩
  obtain ⟨a,k,b,d⟩ := both
  obtain ⟨u,j,e⟩ := pass p k
  refine ⟨u,j,fun v t => ?_⟩
  obtain ⟨q,o,i⟩ := projectHead t e.par
  exact ⟨q,b.trans o,i,fun m => g _ m (d.trans o)⟩

theorem earlier (p : Par x y) (f : Drifts y) : Drifts x := by
  intro l
  obtain ⟨u,j,d⟩ := line p f l (.nil _)
  refine ⟨u,j,fun v m t => ?_⟩
  obtain ⟨_,_,i,n⟩ := d _ t
  exact n (List.mem_flatMap.mpr ⟨_,m,Ray.finite i⟩)

theorem carry (p : Par x y) (f : Drifts y) (l : List Tm) : Transfer l x y := by
  intro z r
  obtain ⟨u,j,d⟩ := line p f l r
  refine ⟨u,j,fun v t => ?_⟩
  obtain ⟨w,a,q,n⟩ := d _ t
  exact ⟨w,a,(Ray.serialize q).map fun _ _ e =>
    ⟨e.1,fun m => n (List.mem_flatMap.mpr ⟨_,m,Ray.finite e.2⟩)⟩⟩

theorem Transfer.trans (a : Transfer l x y) (b : Transfer l y z) : Transfer l x z := by
  intro t r
  obtain ⟨u,j,k⟩ := b t r
  obtain ⟨v,e,d⟩ := a u j
  refine ⟨v,e,fun w i => ?_⟩
  obtain ⟨t',c,s⟩ := d w i
  obtain ⟨g,h,q⟩ := k t' c
  exact ⟨g,h,s.trans q⟩

theorem transport (r : G.Red x y) (f : Drifts y) :
    Drifts x ∧ ∀ l, Transfer l x y := by
  induction r with
  | nil => exact ⟨f,fun _ t h => ⟨t,h,fun u r => ⟨u,r,.nil _⟩⟩⟩
  | cons e _ ih =>
    obtain ⟨h,b⟩ := ih f
    have q := step_imp_par (Ray.single e)
    exact ⟨earlier q h,fun l => (carry q h _).trans (b l)⟩

end FrontierResearch.Count
