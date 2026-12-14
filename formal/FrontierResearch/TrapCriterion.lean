import FrontierResearch.TrapAccess

/-! A failure forces one finite set to intercept every weak head path after every allowed detour. The trap survives closing the term. -/
namespace FrontierResearch.Trap
open Beta Tm Cofinal Strategy Protect Block Ends Count Context Passage
open Diagonal (size ClosedAt Closed)
open Tail (G)
open Ray (stage develops targets)
open Marker
variable {l : List Tm} {F J : Tm → Tm} {r h : Nat} {s : Tm}
open Seal (fill put binder unchanged)
open Root (Member)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b f g t : Tm} {k i j n m o : Nat}

theorem trapped (m : Minimal x) : ∃ l, Traps x l := by
  obtain ⟨l,n,b⟩ := low m
  let k := Proper.need x
  have c := (Proper.least x k).mpr (Nat.le_refl _)
  refine ⟨l ++ terms k n,fun s a y r => ?_⟩
  have q := b s a y (r.map fun _ _ e => ⟨e.1,fun j => e.2 (List.mem_append.mpr (.inl j))⟩)
  have j := (reaches G a.2.recurs a.1).trans (r.map fun _ _ e => e.1)
  apply Classical.byContradiction
  intro f
  apply q
  intro z h
  exact Nat.le_of_not_gt (fun g => f ⟨z,List.mem_append.mpr (.inr
    (bounded (Seal.within c (j.trans (headRed h))) (Nat.le_of_lt g))),h⟩)

theorem rootPhase (m : Minimal x) : ∃ b a, Member x (lam b ⬝ a) := by
  obtain ⟨b,a,r⟩ := m.root
  cases x with
  | var => cases r with | cons e _ => cases Ray.single e
  | lam =>
    obtain ⟨_,h,_⟩ := Diagonal.unLam (ofPath r)
    cases h
  | app f g =>
    apply Classical.byContradiction
    intro e
    have h : Root.NoRoot (f ⬝ g) := by
      intro i b a q
      have p := Seal.phaseMember (show Member _ _ from ⟨refl G _,m.periodic⟩) i
      exact e ⟨_,_,q ▸ p⟩
    have t := (Root.noRoot h m.periodic).1
    obtain ⟨_,_,j,v,_⟩ := Root.splitApp t r
    cases j
    exact t _ v

theorem sealTrap (h : Seal.Test x k a) (p : Traps x l) :
    Traps (fill k a x) (l.map (fill k a)) := by
  intro y d v r
  obtain ⟨u,e,rfl⟩ := Seal.preimage h d
  obtain ⟨w,t,rfl⟩ := Seal.liftAvoid h.inert r
  obtain ⟨z,j,g⟩ := p u e w t
  exact ⟨_,List.mem_map.mpr ⟨z,j,rfl⟩,followPath (F := fill k a) (fun s => s.sub _) g⟩

def Test := ∀ b a, Closed (lam b ⬝ a) → Periodic (lam b ⬝ a) →
  Infinite (lam b ⬝ a) → (∃ l, Traps (lam b ⬝ a) l) → EscapeAt (lam b ⬝ a)

theorem close (t : Test) (n : Nat) (b a : Tm) (c : ClosedAt n (lam b ⬝ a))
    (p : Periodic (lam b ⬝ a)) (d : Infinite (lam b ⬝ a))
    (g : ∃ l, Traps (lam b ⬝ a) l) : EscapeAt (lam b ⬝ a) := by
  induction n generalizing b a with
  | zero => exact t _ _ c p d g
  | succ k ih =>
    obtain ⟨m,h,e⟩ := Seal.marker (size (lam b ⬝ a))
    have q : Seal.Test (lam b ⬝ a) k m := Seal.ofSize p c h e
    obtain ⟨l,f⟩ := g
    apply Seal.reflect q
    exact ih _ _ (Seal.smaller h c) (Seal.sendMember h k (show Member (lam b ⬝ a) _
      from ⟨refl G _,p⟩)).2 (Seal.infinite q d) ⟨_,sealTrap q f⟩

theorem criterion : EscapeCondition ↔ Test := by
  refine ⟨fun e _ _ _ _ g _ => e _ g,fun t => ?_⟩
  apply Classical.byContradiction
  intro c
  obtain ⟨x,m⟩ := minimum c
  obtain ⟨b,a,e,p⟩ := rootPhase m
  obtain ⟨l,g⟩ := trapped m
  exact m.fails.2 (Root.earlier (close t _ b a ((Proper.least _ _).mpr (Nat.le_refl _))
    p (Root.more m.fails.1 e) ⟨l,fun s i => g s ⟨tr G e i.1,i.2⟩⟩) e)

theorem sufficient (t : Test) : ProtectBeta.Goal := Ends.sufficient (criterion.mpr t)

end FrontierResearch.Trap
