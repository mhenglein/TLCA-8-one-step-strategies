import FrontierResearch.SwitchPrefix

/-! In either mode the two test inputs are closed recurrent forks.
They are convertible exactly in swap mode. -/
namespace FrontierResearch.Switch
open Beta Tm Diagonal Strategy Enumeration DirectedBeta ProtectBeta
local infixl:70 " ⬝ " => Tm.app

def Opaque (t : Tm) := ∀ b, ¬ Multi t (lam b)

theorem lastArg {t x y} (d : Opaque t) (f : steps x = []) (p : Multi (t ⬝ x) y) :
    ∃ u, y = u ⬝ x ∧ Multi t u := by
  generalize e : t ⬝ x = z at p
  induction p with
  | refl => exact ⟨_,e.symm,.refl _⟩
  | tail _ s ih =>
    obtain ⟨u,rfl,h⟩ := ih
    cases s with
    | root => exact (d _ h).elim
    | appLeft k => exact ⟨_,rfl,.tail h k⟩
    | appRight k =>
      have m := (mem_steps_iff_step _ _).mpr k
      rw [f] at m
      exact (List.not_mem_nil m).elim

theorem stays {t x} (d : Opaque t) (f : steps x = []) : Opaque (t ⬝ x) := by
  intro b r
  obtain ⟨_,e,_⟩ := lastArg d f r
  cases e

def left (a n : Tm) := fork a n ident swap
def right (a n : Tm) := fork a n swap ident

theorem separate {a n} (d : Closed a) (h : Multi (mode a n) ident) :
    ¬ Converts (left a n) (right a n) := by
  intro c
  have g : Opaque (run a n) := fun _ => opaqueRun d h
  have k : Opaque (layer G ⬝ a ⬝ n) :=
    fun _ r => g _ (Strategy.trans (.tail (.refl _) (.appLeft (.appLeft stepG))) r)
  obtain ⟨z,u,v⟩ := joined c
  obtain ⟨p,e,_⟩ := lastArg (stays (x := ident) k rfl) (x := swap) rfl u
  obtain ⟨q,f,_⟩ := lastArg (stays (x := swap) k rfl) (x := ident) rfl v
  exact (by decide : swap ≠ ident) (Tm.app.inj (e.symm.trans f)).2

def Pair (x y : Tm) := Closed x ∧ Closed y ∧ RecurrentTerm x ∧ RecurrentTerm y ∧
  Branch x ∧ Branch y ∧ x ≠ y

theorem pair {a n} (d : Closed a) (c : Closed n) (u : star a = a) (v : star n = n)
    (h : Multi (mode a n) ident ∨ Multi (mode a n) swap) :
    Pair (left a n) (right a n) := by
  have i : Closed ident := by simp [Closed,ClosedAt,ident]
  have s : Closed swap := by simp [Closed,ClosedAt,swap]
  have k : Closed (layer G ⬝ a ⬝ n) := ⟨⟨closedLayer gClosed,d⟩,c⟩
  refine ⟨⟨⟨k,i⟩,s⟩,⟨⟨k,s⟩,i⟩,?_,?_,distinct _ _ _ _,distinct _ _ _ _,
    fun eq => (by decide : swap ≠ ident) (Tm.app.inj eq).2⟩
  · rcases h with h|h
    · exact enroll u v rfl rfl (((same gClosed d h).app (.refl _)).app (.refl _))
    exact recurrentFlip d c i s u v rfl rfl h
  · rcases h with h|h
    · exact enroll u v rfl rfl (((same gClosed d h).app (.refl _)).app (.refl _))
    exact recurrentFlip d c s i u v rfl rfl h

theorem linked {a n} (d : Closed a) (c : Closed n) (h : Multi (mode a n) swap) :
    Multi (left a n) (right a n) :=
  .tail (flip d c (x := ident) (by simp [Closed,ClosedAt,ident]) h)
    (.appLeft (.appLeft (.appLeft (.appLeft stepG))))

/-- Protect each application by a variable which will receive I.
The input is closed, so that variable is free at every local depth. -/
def protect : Nat → Tm → Tm
  | _, var i => var i
  | k, lam u => lam (protect (k+1) u)
  | k, app f x => var k ⬝ protect k f ⬝ protect k x

theorem protectClosed {k u} (c : ClosedAt k u) : ClosedAt (k+1) (protect k u) := by
  induction u generalizing k with
  | var => exact Nat.lt_succ_of_lt c
  | lam _ ih => exact ih (k := k+1) c
  | app _ _ a b => exact ⟨⟨Nat.lt_succ_self _,a c.1⟩,b c.2⟩

theorem protectStar (k u) : star (protect k u) = protect k u := by
  induction u generalizing k with
  | var => rfl
  | lam _ ih => simp [protect,star,ih]
  | app _ _ a b => simp [protect,star,a,b]

theorem opened {k u} (c : ClosedAt k u) (σ : Nat → Tm) (m : σ k = ident)
    (h : ∀ i, i < k → σ i = var i) : Multi (subst σ (protect k u)) u := by
  induction u generalizing k σ with
  | var i => rw [protect,subst,h i c]; exact .refl _
  | app f x a b =>
    simp only [protect,subst,m]
    have e : Step (ident ⬝ subst σ (protect k f)) (subst σ (protect k f)) := .root (var 0) _
    exact Strategy.trans (.tail (.refl _) (.appLeft e)) ((a c.1 σ m h).app (b c.2 σ m h))
  | lam _ a =>
    apply Multi.lam
    apply a (k := k+1) c (up σ)
    · rw [up,m]; rfl
    intro i hi
    cases i with
    | zero => rfl
    | succ j => rw [up,h j (by omega)]; rfl

theorem literal {r} (c : Closed r) :
    ∃ a, Closed a ∧ star a = a ∧ Multi (a ⬝ ident) r :=
  ⟨lam (protect 0 r),protectClosed c,congrArg lam (protectStar _ _),
    Strategy.trans (.tail (.refl _) (.root _ _)) (opened c (betaSub ident) rfl (by intros; omega))⟩

theorem numeralStar (n) : star (numeral n) = numeral n := by
  have h : star (Boxes.spine 1 (var 0) n) = Boxes.spine 1 (var 0) n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [Boxes.spine,star,ih]
  simp [numeral,star,h]

end FrontierResearch.Switch
