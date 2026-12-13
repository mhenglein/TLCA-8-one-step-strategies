import FrontierResearch.DetourStep

/-! A development resets the height to one. On the periodic terms
of a conversion class the original parallel graph is preserved. -/
namespace FrontierResearch.Detour
open Beta Tm Strategy Cofinal Protect Block Ends
open Tail (G)
open Count (W L)
open Diagonal (size)
open Ray (stage)
local infixl:70 " ⬝ " => Tm.app
variable {n m : Nat} {a b t u v : Tm} {l : List Tm}

theorem reduct (r : G.Red (layer n ⬝ a) t) :
    ∃ m b, t = layer m ⬝ b ∧ G.Red a b := by
  apply r.snocInd (motive := fun t => ∃ m b, t = layer m ⬝ b ∧ G.Red a b)
    ⟨n,a,rfl,.nil _⟩
  rintro _ _ _ ⟨j,b,rfl,p⟩ e
  rcases step.mp (Ray.single e) with rfl|⟨i,_,rfl⟩|⟨c,h,rfl⟩
  · exact ⟨_,_,rfl,p⟩
  · exact ⟨_,_,rfl,p⟩
  · exact ⟨_,_,rfl,p.trans (.one (Ray.edge h))⟩

theorem reset (n a) : star (layer n ⬝ a) = L ⬝ star a := by
  induction n generalizing a with
  | zero => rfl
  | succ i ih =>
    change beta (star (layer i ⬝ var 0)) (star a) = _
    rw [ih]
    exact applyLayer 1 _

theorem phases (n a k) : stage (layer n ⬝ a) (k+1) = L ⬝ stage a (k+1) := by
  induction k with
  | zero => exact reset n a
  | succ k ih =>
    change star (stage (layer n ⬝ a) (k+1)) = _
    rw [ih]
    exact Count.copy _

theorem period : Period (layer n ⬝ a) m ↔ n = 1 ∧ Period a m := by
  unfold Period
  rw [phases]
  constructor
  · intro e
    obtain ⟨j,h⟩ := unique (n := 1) e
    exact ⟨j.symm,h⟩
  rintro ⟨rfl,h⟩
  rw [h]
  rfl

theorem periodic : Periodic (layer n ⬝ a) ↔ n = 1 ∧ Periodic a := by
  constructor
  · rintro ⟨i,r⟩
    exact ⟨(period.mp r).1,i,(period.mp r).2⟩
  rintro ⟨rfl,i,p⟩
  exact ⟨i,period.mpr ⟨rfl,p⟩⟩

theorem member : Root.Member (L ⬝ a) t ↔ ∃ b, t = L ⬝ b ∧ Root.Member a b := by
  constructor
  · intro h
    obtain ⟨n,b,rfl,r⟩ := reduct (n := 1) (reaches G h.2.recurs h.1)
    obtain ⟨rfl,p⟩ := periodic.mp h.2
    exact ⟨b,rfl,down G r,p⟩
  rintro ⟨b,rfl,s,p⟩
  have z := reaches G p.recurs s
  exact ⟨down G (toPath ((Multi.refl L).app (ofPath z))),
    (periodic (n := 1)).mpr ⟨rfl,p⟩⟩

theorem parallel : Par (L ⬝ a) (L ⬝ b) ↔ Par a b := by
  suffices h : ∀ t, Par (L ⬝ a) t → ∃ g c, t = g ⬝ c ∧ Par a c by
    constructor
    · intro e
      obtain ⟨g,c,r,q⟩ := h _ e
      exact (Tm.app.inj r).2.symm ▸ q
    exact .app (par_refl _)
  intro t e
  cases e with
  | app _ h => exact ⟨_,_,rfl,h⟩
  | beta p h =>
    obtain ⟨j,c,e,r⟩ := reduct (n := 0) (toPath (par_imp_multi p))
    obtain rfl : c = var 0 := by
      cases r with
      | nil => rfl
      | cons e _ => cases Ray.single e
    rw [e,applyLayer]
    exact ⟨_,_,rfl,h⟩

end FrontierResearch.Detour
