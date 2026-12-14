import FrontierResearch.PassProduct

/-! A failure with a finite surrounding periodic set would already occur in a strictly smaller periodic term. -/
namespace FrontierResearch.Passage
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b c f g t : Tm} {n m k i j : Nat}
open Diagonal (size ClosedAt Closed)
open Seal (put fill binder unchanged)
open Ray (stage develops)
open Root (Member)
variable {l : List Tm}

def Failure (x : Tm) := Infinite x ∧ ¬ EscapeAt x

theorem Failure.change (d : Failure x) (e : Same G x y) : Failure y :=
  ⟨Root.more d.1 e,fun h => d.2 (Root.earlier h e)⟩

theorem dichotomy (p : Linear k x) (s : Often k x) (d : Failure (fill k a x)) :
    (Failure a ∧ ¬ Infinite x) ∨ (Failure x ∧ ¬ Infinite a) := by
  obtain ⟨t,j,r,_⟩ := d.1 []
  obtain ⟨u,b,_,f,q⟩ := splitMember p s (t := t) (a := a) ⟨j,r⟩
  rcases eitherInfinite p s d.1 with i|i
  · have e : ¬ Infinite a := fun m => d.2 (bothInfinite p s i m)
    exact .inr ⟨⟨i,fun h => d.2 (finitePayload p s q e h)⟩,e⟩
  have e : ¬ Infinite x := fun m => d.2 (bothInfinite p s m i)
  exact .inl ⟨⟨i,fun h => d.2 (finiteFrame p s f e h)⟩,e⟩

theorem smaller (p : Linear k x) (s : Often k x) (f : ¬ Infinite x)
    (h : Member (fill k a x) t) (d : Failure t) :
    ∃ b, Member a b ∧ Failure b ∧ size b < size t := by
  obtain ⟨u,b,rfl,i,j⟩ := splitMember p s h
  have e := (dichotomy p s (d.change (sym G h.1))).resolve_right fun g => f g.1.1
  exact ⟨b,j,e.1.change j.1,(independent p s (land i)).less (persist p s (land i)) b⟩

theorem finiteReducts (h : ∀ y, G.Red x y → y ∈ l) : ¬ Infinite x :=
  fun e => Root.large e (l := l) fun _ m => h _ (land m)

theorem smallerClosed (p : Linear k x) (s : Often k x) (c : Closed a)
    (h : Member (fill k a x) t) (d : Failure t) :
    ∃ y, (Member a y ∨ Member x y) ∧ Failure y ∧ size y < size t := by
  obtain ⟨u,b,rfl,i,j⟩ := splitMember p s h
  have z := independent p s (land i)
  rcases dichotomy p s (d.change (sym G h.1)) with ⟨e,_⟩|⟨e,_⟩
  · exact ⟨b,.inl j,e.change j.1,z.less (persist p s (land i)) b⟩
  have w : 1 < size b := by
    have o := Seal.within c (land j)
    cases b with
    | var n => exact False.elim (Nat.not_lt_zero _ o)
    | lam => exact Nat.succ_lt_succ (positive _)
    | app => exact Nat.succ_lt_succ (Nat.add_pos_left (positive _) _)
  have := z.weight b
  exact ⟨u,.inr i,e.change i.1,by omega⟩

end FrontierResearch.Passage
