import FrontierResearch.ClockProduct

/-! A beta term has an infinite, decidable sequence of different
reducts, all of which can return to its start. Two steps add an I. -/
namespace FrontierResearch.Clock
open Beta Tm Diagonal Strategy DirectedBeta Eff
local infixl:70 " ⬝ " => Tm.app

def I := lam (var 0)
def R := lam (lam (var 0 ⬝ (var 1 ⬝ var 1 ⬝ var 0)))
def D := R ⬝ R
def G := D ⬝ I
def H := lam (var 0 ⬝ (D ⬝ var 0)) ⬝ I

def tick : Nat → Tm
  | 0 => G
  | 1 => H
  | n+2 => I ⬝ tick n

theorem advance (i : Nat) : Step (tick i) (tick (i+1)) := by
  match i with
  | 0 => exact .appLeft (.root _ _)
  | 1 => exact .root _ _
  | n+2 => exact .appRight (advance n)

theorem start (i) : Multi G (tick i) := by
  induction i with
  | zero => exact .refl _
  | succ i ih => exact .tail ih (advance i)

theorem recurrent : RecurrentTerm G := by
  apply (certificate _).mpr
  change Multi H G
  exact .tail (.tail (.refl _) (advance 1)) (.root _ _)

def read : Tm → Nat
  | app f x => if f = I then read x + 2 else if f = D then 0 else 1
  | _ => 0

theorem recognize (i : Nat) : read (tick i) = i := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | n+2 => rw [tick,read,if_pos rfl,recognize n]

theorem different {i j} (e : tick i = tick j) : i = j := by
  rw [← recognize i,← recognize j,e]

variable {σ : Type} {a n : σ → Nat}

theorem tickCode (hn : C a n) : C a (fun x => tick (n x)) := by
  have t : C a (fun x => (tick (n x),tick (n x+1))) := by
    apply C.loop (fun k => (tick k,tick (k+1))) hn
    intro δ d i _ v
    exact v.snd.pair ((C.const _ I).tmApp v.fst)
  exact t.fst

theorem readCode : C code read := by
  refine C.binder (fun _ _ => read) ?_ ?_ ?_ (C.const _ 0) (C.id Tm)
  · intro δ b r k j _ _ _
    exact C.const _ 0
  · intro δ b r k t _ _ _ _
    exact C.const _ 0
  intro δ b r k f x _ _ v _ _ u
  exact ((v.eq (C.const _ I)).cond u.succ.succ
    ((v.eq (C.const _ D)).cond (C.const _ 0) (C.const _ 1))).congr fun i => by simp [read]

def tag (c x : Tm) := lam (var 0 ⬝ c ⬝ x)

theorem left {u v} (x) (e : Step u v) : Step (tag u x) (tag v x) :=
  .lam (.appLeft (.appRight e))

theorem right {u v} (c) (e : Step u v) : Step (tag c u) (tag c v) :=
  .lam (.appRight e)

theorem both {u v x y} (r : Multi u v) (s : Multi x y) :
    Multi (tag u x) (tag v y) :=
  ((Multi.app ((Multi.refl (var 0)).app r) s)).lam

theorem splitStep {c x z} (e : Step (tag c x) z) :
    (∃ t, z = tag t x ∧ Step c t) ∨ ∃ y, z = tag c y ∧ Step x y := by
  cases e with
  | lam a =>
    cases a with
    | appRight b => exact .inr ⟨_,rfl,b⟩
    | appLeft b =>
      cases b with
      | appLeft d => cases d
      | appRight d => exact .inl ⟨_,rfl,d⟩

theorem splitPath {c x z} (e : Multi (tag c x) z) :
    ∃ t y, z = tag t y ∧ Multi c t ∧ Multi x y := by
  induction e with
  | refl => exact ⟨_,_,rfl,.refl _,.refl _⟩
  | tail _ s ih =>
    obtain ⟨t,y,rfl,k,r⟩ := ih
    rcases splitStep s with ⟨w,rfl,a⟩|⟨w,rfl,a⟩
    · exact ⟨_,_,rfl,.tail k a,r⟩
    exact ⟨_,_,rfl,k,.tail r a⟩

end FrontierResearch.Clock
