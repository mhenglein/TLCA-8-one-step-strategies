import FrontierResearch.OriginsPass

/-! Start with the empty prefix. While its endpoint is not the image
of a hit, the preceding phase supplies a longer surviving prefix and
an internal return avoiding the original deletion. -/
namespace FrontierResearch.Origins
open Beta Tm Cofinal Strategy Protect Block Ends Count
open Tail (G)
open Ray (stage develops targets)
open Root (Member)
open LiftHead (Walk Shadow Watched)
open Context (ClearCycle)
variable {x y z u v w a b t f g : Tm} {n m k i j : Nat} {l d : List Tm}

def region (d l : List Tm) := d.flatMap targets ++ l

theorem narrow (h : x ∉ region d l) : x ∉ d.flatMap targets :=
  fun e => h (List.mem_append.mpr (.inl e))

theorem enlarge (h : Catches x l) (d) : Catches x (region d l) := by
  intro u e
  obtain ⟨v,i,q⟩ := h u e
  exact ⟨v,List.mem_append.mpr (.inr i),q⟩

theorem move (c : Catches x l) (a : Member x t) (t' : t ∉ l) : ∃ y, Head t y := by
  obtain ⟨y,b,q⟩ := c t a
  cases q with
  | nil => exact (t' b).elim
  | cons e _ => exact ⟨_,e⟩

/-- A head prefix from a phase, with a safe internal path back. -/
structure Loop (d l : List Tm) (t : Tm) (j m : Nat) (z : Tm) : Prop where
  walk : Walk m (stage t j) z
  safe : Safe (region d l) m (stage t j)
  back : Within d z t

theorem Loop.next (p : Period t k) (a : Member x t) (c : Catches x l)
    (g : ClearCycle (region d l) t) (r : Loop d l t j m z) (h : ¬ Seen (region d l) z) :
    ∃ v n, m < n ∧ Loop d l t (j+k) n v := by
  obtain ⟨u,e⟩ := move (enlarge c d) (Seal.phaseMember a (j+k)) (g _)
  have w := r.walk
  rw [← LiftHead.previous p j] at w
  obtain ⟨v,n,b,s,f,i⟩ := longer e w h
  have q := narrow (r.safe m (Nat.le_refl _) _ r.walk)
  exact ⟨v,n,b,s,f,(inside i q).trans r.back⟩

theorem found (p : Period t k) (a : Member x t) (c : Catches x l)
    (g : ClearCycle (region d l) t) :
    ∃ j m z, Loop d l t j m z ∧ Seen (region d l) z := by
  apply Classical.byContradiction
  intro no
  have step (n : Nat) : ∃ j m z, n ≤ m ∧ Loop d l t j m z := by
    induction n with
    | zero => exact ⟨0,0,t,Nat.le_refl _,.nil _,start (g 0),.nil _⟩
    | succ n ih =>
      obtain ⟨j,m,z,b,r⟩ := ih
      obtain ⟨v,i,h,q⟩ := r.next p a c g (fun w => no ⟨_,_,_,r,w⟩)
      exact ⟨_,_,_,Nat.lt_of_le_of_lt b h,q⟩
  obtain ⟨n,b⟩ := bound p a (enlarge c d)
  obtain ⟨j,m,z,h,q⟩ := step n
  exact Nat.not_le_of_gt (b j m q.safe) h

end FrontierResearch.Origins
