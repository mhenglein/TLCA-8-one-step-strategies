import FrontierResearch.PassRound

/-! Every actual contraction is either a contraction in the payload or a contraction in the surrounding term. Renaming reflection handles payloads below binders. -/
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

theorem renameBack (r : Nat → Nat) (e : Step (ren r x) y) :
    ∃ z, Step x z ∧ y = ren r z := by
  induction x generalizing r y with
  | var => cases e
  | lam b ih =>
    cases e with
    | lam g =>
      obtain ⟨_,d,rfl⟩ := ih _ g
      exact ⟨_,.lam d,rfl⟩
  | app f a ih jh =>
    rw [ren] at e
    generalize eq : ren r f = b at e
    cases e with
    | root =>
      cases f with
      | lam =>
        cases Tm.lam.inj eq
        exact ⟨_,.root _ _,(renBeta _ _ _).symm⟩
      | _ => cases eq
    | appLeft g =>
      rw [← eq] at g
      obtain ⟨_,d,rfl⟩ := ih _ g
      exact ⟨_,.appLeft d,rfl⟩
    | appRight g =>
      obtain ⟨_,d,rfl⟩ := jh _ g
      exact ⟨_,.appRight d,by rw [← eq]; rfl⟩

theorem underFill (k a x) :
    fill k a (lam x) = lam (fill (k+1) (shift 1 a) x) := by
  rw [fill,subst,binder]

theorem separate (p : Regular k x) (e : Step (fill k a x) y) :
    (∃ z, Step x z ∧ y = fill k a z) ∨ ∃ b, Step a b ∧ y = fill k b x := by
  induction x generalizing k y a with
  | var i =>
    by_cases h : i = k
    · subst i
      simp only [fill,subst,put,ite_true] at e ⊢
      exact .inr ⟨_,e,rfl⟩
    simp only [fill,subst,put,if_neg h] at e
    cases e
  | lam x ih =>
    rw [fill,subst,binder] at e
    cases e with
    | lam g =>
      rcases ih (a := shift 1 a) p.body g with ⟨z,d,rfl⟩|⟨t,d,rfl⟩
      · exact .inl ⟨_,.lam d,(underFill ..).symm⟩
      rw [shift_eq] at d
      obtain ⟨_,j,rfl⟩ := renameBack _ d
      exact .inr ⟨_,j,by rw [underFill,shift_eq]⟩
  | app f u ih jh =>
    obtain ⟨q,s,n⟩ := p.parts
    have one : ClosedAt k f ∨ ClosedAt k u := by
      rcases p with g|g
      · cases g with
        | left _ _ h => exact .inr h
        | right h _ => exact .inl h
      exact .inl g.1
    change Step (fill k a f ⬝ fill k a u) y at e
    generalize h : fill k a f = b at e
    cases e with
    | root =>
      obtain ⟨v,rfl,rfl⟩ := fillLam n h
      exact .inl ⟨_,.root _ _,(subBeta _ _ _).symm⟩
    | appLeft g =>
      rw [← h] at g
      rcases ih q g with ⟨z,d,rfl⟩|⟨b,d,rfl⟩
      · exact .inl ⟨_,.appLeft d,rfl⟩
      rcases one with c|c
      · rw [unchanged c] at g
        exact .inl ⟨_,.appLeft g,by
          change _ = fill k a (fill k b f) ⬝ fill k a u
          rw [unchanged (Seal.within c (.one (Ray.edge g)))]⟩
      exact .inr ⟨_,d,congrArg _ ((unchanged c _).trans (unchanged c _).symm)⟩
    | appRight g =>
      subst b
      rcases jh s g with ⟨z,d,rfl⟩|⟨b,d,rfl⟩
      · exact .inl ⟨_,.appRight d,rfl⟩
      rcases one with c|c
      · exact .inr ⟨_,d,congrArg (· ⬝ _) ((unchanged c _).trans (unchanged c _).symm)⟩
      rw [unchanged c] at g
      exact .inl ⟨_,.appRight g,by
        change _ = fill k a f ⬝ fill k a _
        rw [unchanged (Seal.within c (.one (Ray.edge g)))]⟩

end FrontierResearch.Passage
