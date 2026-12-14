import FrontierResearch.NamesBuild

/-! For the induction, include finite periodic sets. Every factor
of an application that fails avoidance must fail it too. -/
namespace FrontierResearch.Names
open Beta Tm Strategy Cofinal Protect Block Eff Anchors
open Tail (G dev)
open Ray (stage targets develops)
open Ends (Infinite EscapeAt)
open Ends.Root (Member Stable)

variable {x y z u v t g f b : Tm} {A : Tm → Prop} {l m : List Tm} {i j : Nat}

open Ends.Root

theorem infiniteOf (c : EscapeAt x) : Infinite x := by
  intro l
  obtain ⟨u,e,d,h,_⟩ := c l
  exact ⟨u,e,d,h⟩

theorem factors (s : Stable f) (p : Periodic f) (r : Periodic u)
    (n : ¬ EscapeAt (app f u)) : ¬ EscapeAt f ∧ ¬ EscapeAt u := by
  constructor
  · intro c
    by_cases b : Infinite u
    · exact n (cross s (infiniteOf c) b)
    obtain ⟨_,h⟩ := small b
    exact n (oneLeft s r c h)
  intro c
  by_cases b : Infinite f
  · exact n (cross s b (infiniteOf c))
  obtain ⟨_,h⟩ := small b
  exact n (oneRight s p c h)

theorem name (a : Complete A) (x) (p : Periodic x) (h : ¬ EscapeAt x) :
    Listed (Named A) x := by
  induction x with
  | var i => exact ⟨_,refl G _,p,.atom i⟩
  | lam x ih =>
    obtain ⟨y,e,q⟩ := unwrap (show Member (lam x) (lam x) from ⟨refl G _,p⟩)
    cases Tm.lam.inj e
    obtain ⟨t,s,r,m⟩ := ih q.2 (fun c => h (underBinder c))
    have b := wrap (show Member x t from ⟨s,r⟩)
    exact ⟨_,b.1,b.2,.binder m⟩
  | app f u ih jh =>
    by_cases k : ∃ n b v, stage (app f u) n = app (lam b) v
    · obtain ⟨n,b,v,j⟩ := k
      have e := down G (develops (app f u) n)
      obtain ⟨i,g⟩ := p
      have q : Periodic (stage (app f u) n) := ⟨i,Phase.shift g n⟩
      rw [j] at e q
      obtain ⟨t,s,r,m⟩ := a _ q rfl (fun c => h (Ends.Root.earlier c e))
      exact ⟨t,tr G e s,r,.redex _ m⟩
    obtain ⟨s,q,r⟩ := noRoot (fun i b t e => k ⟨i,b,t,e⟩) p
    obtain ⟨i,j⟩ := factors s q r h
    obtain ⟨g,l,b,y⟩ := ih q i
    obtain ⟨v,d,c,z⟩ := jh r j
    have m := pair s (show Member f g from ⟨l,b⟩) (show Member u v from ⟨d,c⟩)
    have w : isLam g = false := by
      have o := reaches G b.recurs l
      cases g with
      | var | app => rfl
      | lam => exact (s _ o).elim
    exact ⟨_,m.1,m.2,.product w y z⟩

theorem covers (a : Complete A) : CoversFailures (Named A) := by
  intro x i b
  obtain ⟨t,e,p,_⟩ := i []
  obtain ⟨u,s,q,h⟩ := name a t p (fun c => b (Ends.Root.earlier c e))
  exact ⟨u,tr G e s,q,h⟩

end FrontierResearch.Names
