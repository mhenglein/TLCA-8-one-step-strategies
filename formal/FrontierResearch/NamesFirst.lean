import FrontierResearch.NamesProgram

/-! From an arbitrary periodic name take the first root on its development cycle. -/
namespace FrontierResearch.Names
open Beta Tm Strategy Cofinal Protect Block Eff Anchors
open Tail (G dev)
open Ray (stage targets develops)
open Ends (Infinite EscapeAt)
open Ends.Root (Member Stable)

variable {x y z u v t g f b : Tm} {A : Tm → Prop} {l m : List Tm} {i j : Nat}

def First (t : Tm) (i : Nat) :=
  root (stage t i) = true ∧ ∀ j ∈ List.range i, root (stage t j) = false

def Extract (A : Tm → Prop) (x : Tm) :=
  ∃ t, Periodic t ∧ A t ∧ ∃ i, First t i ∧ stage t i = x

theorem firstAt (h : root (stage t i) = true) : ∃ j, First t j := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases e : ∃ j, j < i ∧ root (stage t j) = true
    · obtain ⟨j,l,r⟩ := e
      exact ih j l r
    exact ⟨i,h,fun j l => Bool.eq_false_iff.mpr fun a => e ⟨j,List.mem_range.mp l,a⟩⟩

theorem existsFirst (p : Periodic t) (s : Member t x) (r : root x = true) :
    ∃ j, First t j := by
  cases t with
  | var => rw [varOnly s] at r; contradiction
  | lam =>
    obtain ⟨_,e,_⟩ := Ends.Root.unwrap s
    rw [e] at r
    contradiction
  | app f u =>
    by_cases b : ∃ j, root (stage (app f u) j) = true
    · obtain ⟨j,h⟩ := b
      exact firstAt h
    have k : Ends.Root.NoRoot (app f u) := by
      intro j x y e
      exact b ⟨j,by rw [e]; rfl⟩
    exact Bool.noConfusion (r.symm.trans (noHead (Ends.Root.noRoot k p).1 s))

theorem firstUnique (a : First t i) (b : First t j) : i = j := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_lt fun h =>
      Bool.noConfusion (b.1.symm.trans (a.2 _ (List.mem_range.mpr h)))
  exact Nat.le_of_not_lt fun h =>
    Bool.noConfusion (a.1.symm.trans (b.2 _ (List.mem_range.mpr h)))

theorem extractRoots : Roots (Extract A) := by
  rintro _ ⟨t,⟨k,p⟩,_,i,a,rfl⟩
  exact ⟨⟨k,Phase.shift p i⟩,a.1⟩

theorem extractUnique (c : Unique A) : Unique (Extract A) := by
  rintro _ _ _ _ ⟨t,p,a,i,h,rfl⟩ ⟨u,q,b,j,g,rfl⟩ s
  have m := tr G (down G (develops t i)) (tr G s (sym G (down G (develops u j))))
  cases c t u p q a b m
  rw [firstUnique h g]

theorem extractHits (c : CoversFailures A) : Initial (Extract A) := by
  intro x p r d e
  obtain ⟨t,s,q,b⟩ := c _ d e
  obtain ⟨i,h⟩ := existsFirst q ⟨sym G s,p⟩ r
  have m : Extract A (stage t i) := ⟨t,q,b,i,h,rfl⟩
  exact ⟨_,tr G s (down G (develops t i)),(extractRoots _ m).1,m⟩

end FrontierResearch.Names
