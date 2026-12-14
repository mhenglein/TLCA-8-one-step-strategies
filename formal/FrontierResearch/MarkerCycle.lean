import FrontierResearch.MarkerSpine

/-! At a position of least depth on a head cycle, a passage occurs before or at the next root contraction. -/
namespace FrontierResearch.Marker
open Beta Tm Cofinal Strategy Protect Block Ends Count Context Passage
open Diagonal (size ClosedAt Closed)
open Tail (G)
open Seal (fill put binder unchanged)
open Root (Member)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b f g t : Tm} {k i j n m o : Nat}

theorem found (h : Bottom k n x) (d : Depth k x n) (c : Cover 0 k x u)
    (p : Path Head x y) (b : Rooted y) :
    ∃ z v, Path Head x z ∧ Path Head u v ∧ Packet k n z v := by
  induction p generalizing u with
  | nil =>
    obtain ⟨b,a,rfl⟩ := b
    have r : Head (lam b ⬝ a) (beta b a) := .root _ _
    rcases action r d c with w|⟨j,rfl,t⟩|⟨w,_⟩
    · exact ⟨_,_,.nil _,.nil _,w⟩
    · exact (Nat.not_succ_le_self _ (h.2 _ (.one r) _ t)).elim
    exact (w ⟨_,_,rfl⟩).elim
  | cons e _ ih =>
    rcases action e d c with w|⟨j,rfl,t⟩|⟨_,w⟩
    · exact ⟨_,_,.nil _,.nil _,w⟩
    · exact (Nat.not_succ_le_self _ (h.2 _ (.one e) _ t)).elim
    obtain ⟨_,r,g⟩ := c.forward e
    obtain ⟨z,v,q,j,t⟩ := ih (descend h (.one e)) w g b
    exact ⟨z,v,.cons e q,.cons r j,t⟩

def FiniteBelow (x : Tm) := ∃ l : List Tm, ∀ y, G.Red x y → y ∈ l

theorem finiteFrame (f : FiniteBelow (fill k a x)) (c : ClosedAt (k+1) x) :
    FiniteBelow x := by
  obtain ⟨l,h⟩ := f
  obtain ⟨m,b⟩ := limit l
  refine ⟨terms (k+1) m,fun y p => bounded (Seal.within c p) ?_⟩
  exact Nat.le_trans (grows (put k a) y) (Nat.le_of_lt (b _ (h _ (Seal.forward _ _ p))))

/-- An actual filling may have met substitutions for binders.
Cover needs only the correspondence of shapes outside the hole. -/
theorem separate (p : Linear k x) (f : FiniteBelow x) (h : ¬ Exposes k x)
    (c : Cover 0 k x u) (t : ∀ v, Path Head u v → ∃ b a, G.Red v (lam b ⬝ a)) :
    ∃ z a b, Path Head x (fill k a z) ∧ Path Head u (fill k b z) ∧
      Linear k z ∧ Often k z ∧ FiniteBelow z := by
  obtain ⟨l,g⟩ := f
  obtain ⟨y,n,r,d,s⟩ := bottom p l g
  obtain ⟨_,e⟩ := ReturnHead.length r
  obtain ⟨v,w,j⟩ := c.walk e
  obtain ⟨_,_,a⟩ := t v w.path
  obtain ⟨_,m,i⟩ := rootHead a
  obtain ⟨_,o,b⟩ := backRoot j (fun ⟨_,u,g⟩ => h ⟨_,r.trans u,g⟩) m i
  obtain ⟨_,_,q,u',z,a,X,k',rfl,A,D,B,rfl,rfl⟩ := found s d j o b
  have L := r.trans q
  have ⟨j₁,j₂⟩ := repeated (descend s q) (p.tail (headRed L)) A B D
  exact ⟨X,z,a,L,w.path.trans u',j₁,j₂,
    finiteFrame ⟨l,fun _ t => g _ ((headRed L).trans t)⟩ B⟩

end FrontierResearch.Marker
