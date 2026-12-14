import FrontierResearch.PassFill

/-! Complete development acts on the two coordinates separately. -/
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

abbrev Regular (k : Nat) (x : Tm) := Slot k x ∨ ClosedAt k x

theorem Regular.parts (p : Regular k (f ⬝ a)) :
    Regular k f ∧ Regular k a ∧ f ≠ var k := by
  have g (h : ClosedAt k f) : f ≠ var k := by
    rintro rfl
    exact Nat.lt_irrefl _ h
  rcases p with p|p
  · cases p with
    | left s e c => exact ⟨.inl s,.inr c,e⟩
    | right c s => exact ⟨.inr c,.inl s,g c⟩
  exact ⟨.inr p.1,.inr p.2,g p.1⟩

theorem Regular.body (p : Regular k (lam b)) : Regular (k+1) b := by
  rcases p with p|p
  · cases p with | lam g => exact .inl g
  exact .inr p

theorem round (p : Regular k x) (a) : star (fill k a x) = fill k (star a) (star x) := by
  induction x generalizing k a with
  | var i =>
    simp only [fill,subst,put,star]
    split <;> rfl
  | lam x ih =>
    have h := ih p.body (shift 1 a)
    rw [shift_eq,Rotor.starRen] at h
    simp only [fill,subst,binder,star,shift_eq]
    exact congrArg lam h
  | app f b ih jh =>
    obtain ⟨s,t,h⟩ := p.parts
    have l := ih s a
    have r := jh t a
    change star (fill k a f ⬝ fill k a b) = _
    by_cases m : ∃ d, f = lam d
    · obtain ⟨d,rfl⟩ := m
      simp only [fill,subst,star] at l
      rw [fill,subst,star,Tm.lam.inj l,r,star,fill,subBeta]
    have n : ∀ u, fill k a f ≠ lam u := fun u e => m (by
      obtain ⟨_,q,_⟩ := fillLam h e
      exact ⟨_,q⟩)
    rw [Seal.nonHead n,l,r,Seal.nonHead (fun d e => m ⟨d,e⟩)]
    rfl

theorem rounds (p : Linear k x) (c : Often k x) (a n) :
    stage (fill k a x) n = fill k (stage a n) (stage x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change star (stage _ _) = fill k (star (stage _ _)) (star (stage _ _))
    rw [ih,round (.inl (independent p c (develops _ _)))]

end FrontierResearch.Passage
