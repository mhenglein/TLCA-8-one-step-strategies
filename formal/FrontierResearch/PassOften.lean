import FrontierResearch.PassVisit

/-! Two visits suffice for one surviving step. This proves persistence at every finite position of the new head path, without assuming that all projected steps move. -/
namespace FrontierResearch.Passage
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b c f g t : Tm} {n m k i j o : Nat}
open LiftHead (Walk)

def Often (o : Nat) (x : Tm) := ∀ z, Path Head x z → ∃ u, Path Head z u ∧ Visit o u

theorem Often.later (c : Often o x) (p : Path Head x y) : Often o y :=
  fun _ q => c _ (p.trans q)

def Ahead (o : Nat) (x y : Tm) := ∃ u v w, Path Head x u ∧ Path Head y v ∧ Visit o v ∧
    Head v w ∧ Sweep Free u w

theorem Ahead.before (p : Ahead o u v) (a : Path Head x u) (b : Path Head y v) :
    Ahead o x y := by
  obtain ⟨_,_,_,h,k,g,f,i⟩ := p
  exact ⟨_,_,_,a.trans h,b.trans k,g,f,i⟩

theorem afterLoss (a : Linear o x) (p : Sweep (Watch o) x y)
    (r : Path Head x u) (h : Visit o u) : Ahead o x y := by
  induction r generalizing y with
  | nil =>
    obtain ⟨_,e⟩ := h.next
    rcases checkpoint h (a _ (.nil _)) e p with ⟨g,_,q,s⟩|⟨d,_⟩
    · exact ⟨_,_,_,.one e,.nil _,g,q,s⟩
    · exact False.elim (d rfl)
  | @cons x t u e _ ih =>
    by_cases b : Visit o x
    · rcases checkpoint b (a _ (.nil _)) e p with ⟨g,_,q,s⟩|⟨d,_⟩
      · exact ⟨_,_,_,.one e,.nil _,g,q,s⟩
      · exact False.elim (d rfl)
    obtain ⟨v,q,s⟩ := project (o := o) e p (fun _ => b) (fun _ g => g)
    exact (ih (a.tail (headRed (.one e))) s h).before (.one e) q

theorem advance (a : Linear o x) (c : Often o x) (p : Sweep Free x y) : Ahead o x y := by
  obtain ⟨_,r,h⟩ := c _ (.nil _)
  obtain ⟨_,q,g⟩ := projectPath r p
  obtain ⟨_,e⟩ := h.next
  have b := r.trans (.one e)
  rcases checkpoint h (a _ (headRed r)) e g with ⟨d,_,j,t⟩|⟨_,s⟩
  · exact ⟨_,_,_,b,q,d,j,t⟩
  obtain ⟨_,w,i⟩ := c _ b
  exact (afterLoss (a.tail (headRed b)) s w i).before b q

theorem suffix (r : Walk n y z) (h : Path Head y v) (g : Head v u) :
    Path Head z v ∨ ∃ i, i < n ∧ Walk i u z := by
  induction r with
  | nil => exact .inl h
  | cons e _ ih =>
    cases h with
    | nil =>
      cases g.unique e
      exact .inr ⟨_,Nat.lt_succ_self _,by assumption⟩
    | cons k s =>
      cases k.unique e
      rcases ih s with h|⟨_,a,b⟩
      · exact .inl h
      · exact .inr ⟨_,Nat.lt_succ_of_lt a,b⟩

theorem reach (a : Linear o x) (c : Often o x) (p : Sweep Free x y)
    (r : Walk n y z) : ∃ u, Path Head z u ∧ Visit o u := by
  induction n using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    obtain ⟨_,_,_,h,q,b,g,i⟩ := advance a c p
    rcases suffix r q g with t|⟨k,j,w⟩
    · exact ⟨_,t,b⟩
    exact ih k j (a.tail (headRed h)) (c.later h) i w

theorem persist (a : Linear o x) (c : Often o x) (p : G.Red x y) : Often o y := by
  induction p with
  | nil => exact c
  | cons e _ ih =>
    apply ih (a.tail (.one e))
    intro z r
    obtain ⟨_,s⟩ := ReturnHead.length r
    exact reach a c (single (Ray.single e)) s

end FrontierResearch.Passage
