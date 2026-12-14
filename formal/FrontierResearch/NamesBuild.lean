import FrontierResearch.NamesTests

/-! Close the root names under the constructors where reduction is
componentwise. For a recurrent non-abstraction the left child cannot
become an abstraction later. -/
namespace FrontierResearch.Names
open Beta Tm Strategy Cofinal Protect Block Eff Anchors
open Tail (G dev)
open Ray (stage targets develops)
open Ends (Infinite EscapeAt)
open Ends.Root (Member Stable)

variable {x y z u v t g f b : Tm} {A : Tm → Prop} {l m : List Tm} {i j : Nat}

def isLam : Tm → Bool
  | lam _ => true
  | _ => false

theorem stable (p : Periodic f) (h : isLam f = false) : Stable f := by
  intro b r
  obtain ⟨w,e,_⟩ := Diagonal.unLam (ofPath (p.recurs _ r))
  rw [e] at h
  contradiction

inductive Named (A : Tm → Prop) : Tm → Prop where
  | redex (t : Tm) : A t → Named A t
  | atom (i : Nat) : Named A (var i)
  | binder {t : Tm} : Named A t → Named A (lam t)
  | product {f u : Tm} : isLam f = false → Named A f → Named A u → Named A (app f u)

open Ends.Root (pair unpair wrap unwrap)

theorem Named.period (a : Roots A) (h : Named A x) : Periodic x := by
  induction h with
  | redex t m => exact (a t m).1
  | atom => exact ⟨0,rfl⟩
  | @binder t _ j => exact (wrap (show Member t t from ⟨refl G _,j⟩)).2
  | @product f u b _ _ i j =>
    exact (pair (stable i b) (show Member f f from ⟨refl G _,i⟩)
      (show Member u u from ⟨refl G _,j⟩)).2

theorem rootShape (h : root x = true) : ∃ u v, x = app (lam u) v := by
  unfold root at h
  split at h
  · exact ⟨_,_,rfl⟩
  contradiction

theorem varOnly (h : Member (var i) t) : t = var i := by
  have r := reaches G h.2.recurs h.1
  cases r with
  | nil => rfl
  | cons e _ => cases Ray.single e

theorem noHead (s : Stable f) (h : Member (app f u) t) : root t = false := by
  obtain ⟨g,b,rfl,j,_⟩ := unpair s h
  have m := reaches G j.2.recurs j.1
  cases g with
  | var | app => rfl
  | lam => exact (s _ m).elim

theorem onlyRoot (a : Roots A) (r : root x = true) (s : Same G x y)
    (p : Periodic x) (h : Named A y) : A y := by
  have e : Member y x := ⟨sym G s,p⟩
  cases h with
  | redex _ k => exact k
  | atom => rw [varOnly e] at r; contradiction
  | binder =>
    obtain ⟨_,k,_⟩ := unwrap e
    rw [k] at r
    contradiction
  | product b f _ => exact Bool.noConfusion (r.symm.trans (noHead (stable (f.period a) b) e))

theorem unique (a : Roots A) (c : Unique A) : Unique (Named A) := by
  intro x y p q e h s
  induction e generalizing y with
  | redex t b => exact c _ _ p q b (onlyRoot a (a t b).2 s p h) s
  | atom => exact (varOnly ⟨s,q⟩).symm
  | @binder t k ih =>
    obtain ⟨v,rfl,z⟩ := unwrap (show Member (lam t) y from ⟨s,q⟩)
    cases h with
    | redex _ b => have := (a _ b).2; contradiction
    | binder j => exact congrArg lam (ih v (k.period a) z.2 j z.1)
  | @product f u b k m ih jh =>
    have st := stable (k.period a) b
    obtain ⟨g,v,rfl,i,j⟩ := unpair st (show Member (app f u) y from ⟨s,q⟩)
    cases h with
    | redex _ w => exact Bool.noConfusion ((a _ w).2.symm.trans (noHead st ⟨s,q⟩))
    | product _ z l =>
      rw [ih g (k.period a) i.2 z i.1,jh v (m.period a) j.2 l j.1]

end FrontierResearch.Names
