import FrontierResearch.LiftHeadEscape

/-! A path along the weak head can be reversed around a periodic
orbit if all its phases avoid the parallel targets of the deleted
vertices. Project one step to at most one step and spend the first
source step on the development itself. -/
namespace FrontierResearch.ReturnHead
open Beta Tm Cofinal Strategy Protect Block Ends Count
open Tail (G)
open Ray (stage targets develops)
open LiftHead (Walk)
variable {x y z t u v : Tm} {n i k : Nat} {l : List Tm}

theorem one (e : Head x u) (p : Par x y) :
    Par u y ∨ ∃ v, Head y v ∧ Par u v := by
  induction e generalizing y with
  | root =>
    cases p with
    | app f a =>
      cases f with
      | lam b =>
        refine .inr ⟨_,.root _ _,Par.sub b (σ := betaSub _) (τ := betaSub _) ?_⟩
        intro i
        cases i with
        | zero => exact a
        | succ => exact .var _
    | beta b a =>
      refine .inl (Par.sub b (σ := betaSub _) (τ := betaSub _) ?_)
      intro i
      cases i with
      | zero => exact a
      | succ => exact .var _
  | left e ih =>
    cases p with
    | app f a =>
      rcases ih f with q|⟨v,r,q⟩
      · exact .inl (.app q a)
      exact .inr ⟨_,.left r,.app q a⟩
    | beta => cases e

theorem project (w : Walk n x u) (p : Par x y) :
    ∃ m v, m ≤ n ∧ Walk m y v ∧ Par u v := by
  induction w generalizing y with
  | nil => exact ⟨_,_,Nat.le_refl _,.nil _,p⟩
  | cons e _ ih =>
    rcases one e p with q|⟨z,j,q⟩
    · obtain ⟨m,v,b,s,r⟩ := ih q
      exact ⟨_,_,Nat.le.step b,s,r⟩
    obtain ⟨m,v,b,s,r⟩ := ih q
    exact ⟨_,_,Nat.succ_le_succ b,.cons j s,r⟩

theorem safe (q : Par u v) (h : v ∉ l.flatMap targets) : Avoid l u v :=
  (Ray.serialize q).map fun _ _ e =>
    ⟨e.1,fun m => h (List.mem_flatMap.mpr ⟨_,m,Ray.finite e.2⟩)⟩

def Clear (l : List Tm) (t : Tm) :=
  ∀ i, Miss (l.flatMap targets) (stage t i)

theorem phase (h : Clear l t) (j : Nat) : stage t j ∉ l.flatMap targets :=
  fun a => h j _ a (.nil _)

theorem around (h : Clear l t) (i j : Nat) (b : i ≤ j) :
    Avoid l (stage t i) (stage t j) := by
  induction b with
  | refl => exact .nil _
  | @step j _ ih => exact ih.trans (safe (par_star (par_refl _)) (phase h (j+1)))

theorem back (p : Period t k) (h : Clear l t) (w : Walk n (stage t i) z) :
    Avoid l z t := by
  induction n using Nat.strongRecOn generalizing z i with
  | ind n ih =>
    cases w with
    | nil =>
      obtain ⟨j,b,e⟩ := hit p i
      rw [e]
      have a := around h j (k+1) (Nat.le_of_lt (List.mem_range.mp b))
      rwa [show stage t (k+1) = t from p] at a
    | @cons a b c m e r =>
      obtain ⟨j,v,g,y,q⟩ := project r (LiftHead.first e)
      have o : Walk j (stage t (i+1)) v := y
      have d := safe q (l := l) (fun u => h (i+1) _ u o.path)
      exact d.trans (ih j (Nat.lt_succ_of_le g) o)

end FrontierResearch.ReturnHead
