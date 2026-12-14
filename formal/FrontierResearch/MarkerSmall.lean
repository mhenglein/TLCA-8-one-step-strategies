import FrontierResearch.MarkerCycle

/-! In a smallest failing class every term reaches a root redex. In particular there is no passive trailing argument. -/
namespace FrontierResearch.Marker
open Beta Tm Cofinal Strategy Protect Block Ends Count Context Passage
open Diagonal (size ClosedAt Closed)
open Tail (G)
open Seal (fill put binder unchanged)
open Root (Member)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b f g t : Tm} {k i j n m o : Nat}

open Root
open Ray (stage develops)

structure Minimal (x : Tm) : Prop where
  periodic : Periodic x
  fails : Failure x
  first : ∀ y, Periodic y → Failure y → size x ≤ size y

theorem minimum (d : ¬ EscapeCondition) : ∃ x, Minimal x := by
  apply Classical.byContradiction
  intro w
  apply d
  intro x h
  apply Classical.byContradiction
  intro j
  obtain ⟨t,e,p,_⟩ := h []
  let P (n : Nat) := ∃ y, size y = n ∧ Periodic y ∧ Failure y
  have f : Failure x := ⟨h,j⟩
  obtain ⟨_,⟨y,rfl,t,g⟩,a⟩ := least (p := P) (n := size t) ⟨_,rfl,p,f.change e⟩
  exact w ⟨y,t,g,fun v i b => a _ ⟨v,rfl,i,b⟩⟩

theorem Minimal.shorter (h : Minimal x) (a : size y < size x) (p : Periodic y)
    (i : Infinite y) : EscapeAt y :=
  Classical.byContradiction fun q => Nat.not_le_of_gt a (h.first _ p ⟨i,q⟩)

theorem Minimal.root (h : Minimal x) : ∃ b a, G.Red x (lam b ⬝ a) := by
  have f := h.fails.1
  have p := h.periodic
  have d := h.fails.2
  cases x with
  | var i =>
    obtain ⟨t,e,v,z⟩ := f [var i]
    cases reaches G v.recurs e with
    | nil => exact (z (.head _)).elim
    | cons u _ => cases Ray.single u
  | lam x =>
    obtain ⟨_,e,b⟩ := unwrap (show Member (lam x) (lam x) from ⟨refl G _,p⟩)
    cases Tm.lam.inj e
    apply (d (underBinder (h.shorter (Nat.lt_succ_self _) b.2 ?_))).elim
    intro l
    obtain ⟨t,i,v,m⟩ := f (l.map lam)
    obtain ⟨u,rfl,q⟩ := unwrap ⟨i,v⟩
    exact ⟨u,q.1,q.2,fun j => m (List.mem_map.mpr ⟨u,j,rfl⟩)⟩
  | app g a =>
    by_cases r : NoRoot (g ⬝ a)
    · obtain ⟨s,pg,pa⟩ := noRoot r p
      by_cases i : Infinite g
      · by_cases j : Infinite a
        · exact (d (cross s i j)).elim
        obtain ⟨_,b⟩ := small j
        exact (d (oneLeft s pa (h.shorter (by rw [size]; omega) pg i) b)).elim
      obtain ⟨l,c⟩ := small i
      by_cases j : Infinite a
      · exact (d (oneRight s pg (h.shorter (by rw [size]; omega) pa j) c)).elim
      obtain ⟨m,b⟩ := small j
      apply False.elim
      apply large (l := Box l m) f
      intro t y
      obtain ⟨v,u,rfl,k,w⟩ := unpair s y
      exact box (c _ k) (b _ w)
    apply Classical.byContradiction
    intro b
    exact r fun n z u e => b ⟨z,u,e ▸ develops (g ⬝ a) n⟩

theorem exposes (m : Minimal t) (p : Linear k x) (f : FiniteBelow x)
    (c : Cover 0 k x u) (v : Same G u t) : Exposes k x := by
  apply Classical.byContradiction
  intro h
  obtain ⟨b,a,e⟩ := m.root
  have g : ∀ y, Path Head u y → ∃ b a, G.Red y (lam b ⬝ a) :=
    fun _ r => ⟨b,a,(reaches G m.periodic.recurs (tr G (sym G (down G (headRed r))) v)).trans e⟩
  obtain ⟨z,_,w,_,q,i,j,l,r⟩ := separate p f h c g
  have y : Member (fill k w z) t := ⟨tr G (sym G (down G (headRed q))) v,m.periodic⟩
  obtain ⟨u,s,a,b⟩ := smaller i j (finiteReducts r) y m.fails
  exact Nat.not_le_of_gt b (m.first _ s.2 a)

end FrontierResearch.Marker
