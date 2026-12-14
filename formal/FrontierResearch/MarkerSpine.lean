import FrontierResearch.MarkerReturn

/-! A root contraction forces the marker to participate. Until then it can stay in a trailing argument, change hands, or lose a binder. -/
namespace FrontierResearch.Marker
open Beta Tm Cofinal Strategy Protect Block Ends Count Context Passage
open Diagonal (size ClosedAt Closed)
open Tail (G)
open Seal (fill put binder unchanged)
open Root (Member)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b f g t : Tm} {k i j n m o : Nat}

def Rooted (x : Tm) := ∃ b a, x = lam b ⬝ a

theorem internal (p : Inner x y) (e : Rooted y) : Rooted x := by
  obtain ⟨b,a,rfl⟩ := e
  cases p with
  | right => exact ⟨_,_,rfl⟩
  | left j => cases j; exact ⟨_,_,rfl⟩

theorem rootHead (q : G.Red x (lam b ⬝ a)) : ∃ y, Path Head x y ∧ Rooted y := by
  obtain ⟨y,r,p⟩ := standard q
  refine ⟨y,r,?_⟩
  have e : Rooted (lam b ⬝ a) := ⟨_,_,rfl⟩
  clear r q
  generalize lam b ⬝ a = z at p e
  induction p with
  | nil => exact e
  | cons h _ ih => exact internal h (ih e)

theorem backRoot (c : Cover 0 k x u) (h : ¬ Exposes k x)
    (p : Path Head u v) (e : Rooted v) : ∃ y, Path Head x y ∧ Rooted y := by
  induction p generalizing x with
  | nil =>
    obtain ⟨b,a,rfl⟩ := e
    cases c with
    | slot => exact (h ⟨_,.nil _,rfl⟩).elim
    | app q _ =>
      cases q with
      | slot => exact (h ⟨_,.nil _,rfl⟩).elim
      | lam => exact ⟨_,.nil _,_,_,rfl⟩
  | cons g _ ih =>
    rcases c.reflect g with t|⟨_,j,w⟩
    · exact (h ⟨_,.nil _,t⟩).elim
    obtain ⟨_,r,d⟩ := ih w (fun ⟨_,s,t⟩ => h ⟨_,.cons j s,t⟩) e
    exact ⟨_,.cons j r,d⟩

/-- Both terms have the same outer part. In one we see the marked
argument, in the other its actual value, possibly after substitution. -/
def Packet (k n : Nat) (x u : Tm) :=
  ∃ a b z i, n = i+1 ∧ Depth k a i ∧ Visit k z ∧ ClosedAt (k+1) z ∧
    x = fill k a z ∧ u = fill k b z

theorem action (p : Head x y) (d : Depth k x n) (c : Cover 0 k x u) :
    Packet k n x u ∨ (∃ j, n = j+1 ∧ Depth k y j) ∨ (¬ Rooted x ∧ Depth k y n) := by
  induction p generalizing u n with
  | root b a =>
    cases d with
    | left t z =>
      cases t with
      | lam t => exact .inr (.inl ⟨_,rfl,t.beta z⟩)
    | right f w =>
      cases c with
      | app h i =>
        cases h.plain f
        rename_i value
        have s : ClosedAt (k+1) (lam b) :=
          (Proper.least _ _).mpr (Nat.le.step ((Proper.least _ _).mp f))
        refine .inl ⟨a,value,lam b ⬝ var k,_,rfl,w,.root _,⟨s,Nat.lt_succ_self _⟩,?_,?_⟩
        · change _ = fill k a (lam b) ⬝ fill k a (var k)
          rw [unchanged f,fill,subst,put,if_pos rfl]
        · change _ = fill k value (lam b) ⬝ fill k value (var k)
          rw [unchanged f,fill,subst,put,if_pos rfl]
  | @left x y a h ih =>
    have s : ¬ Rooted (x ⬝ a) := by
      rintro ⟨b,z,e⟩
      cases (Tm.app.inj e).1
      cases h
    cases d with
    | right f w => exact .inr (.inr ⟨s,.right (Seal.within f (headRed (.one h))) w⟩)
    | left t z =>
      cases c with
      | app m c =>
        cases c.plain z
        rcases ih t m with ⟨b,v,outer,j,rfl,p,q,g,rfl,rfl⟩|⟨_,rfl,p⟩|⟨_,w⟩
        · have f := (Proper.least _ _).mpr (Nat.le.step ((Proper.least _ _).mp z))
          refine .inl ⟨b,v,outer ⬝ a,j,rfl,p,.left q,⟨g,f⟩,?_,?_⟩
          · exact congrArg (Tm.app _) (unchanged z b).symm
          · exact congrArg (Tm.app _) (unchanged z v).symm
        · exact .inr (.inl ⟨_,rfl,.left p z⟩)
        · exact .inr (.inr ⟨s,.left w z⟩)

end FrontierResearch.Marker
