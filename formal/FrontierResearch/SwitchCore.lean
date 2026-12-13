import FrontierResearch.ProtectBeta

/-! Two closed beta terms with a numerical switch. A normal program
literal keeps the first complete development to just one contraction. -/
namespace FrontierResearch.Switch
open Beta Tm Diagonal Strategy DirectedBeta ProtectBeta
open Numerals (shift_closed)
local infixl:70 " ⬝ " => Tm.app

def ident := lam (var 0)
def swap := lam (lam (lam (var 2 ⬝ var 0 ⬝ var 1)))
def mode (a n : Tm) := a ⬝ ident ⬝ n ⬝ lam swap ⬝ ident
def layer (z : Tm) := lam (lam (mode (var 1) (var 0) ⬝ (z ⬝ var 1 ⬝ var 0)))
def W := lam (layer (var 2 ⬝ var 2))
def G := W ⬝ W
def run (a n : Tm) := G ⬝ a ⬝ n
def fork (a n x y : Tm) := layer G ⬝ a ⬝ n ⬝ x ⬝ y

theorem gClosed : Closed G := by simp [Closed,ClosedAt,G,W,layer,mode,ident,swap]
theorem closedLayer {z : Tm} (c : Closed z) : Closed (layer z) := by
  have h := weaken (weaken c)
  simp [Closed,ClosedAt,layer,mode,ident,swap] at h ⊢
  exact h

theorem stepG : Step G (layer G) := Step.root _ _
theorem onlyG : steps G = [layer G] := rfl

theorem distinct (a n x y) : Branch (fork a n x y) := by
  have a₁ : Step (fork a n x y)
      (beta (lam (mode (var 1) (var 0) ⬝ (G ⬝ var 1 ⬝ var 0))) a ⬝ n ⬝ x ⬝ y) :=
    .appLeft (.appLeft (.appLeft (.root _ _)))
  have a₂ : Step (fork a n x y) (layer (layer G) ⬝ a ⬝ n ⬝ x ⬝ y) :=
    .appLeft (.appLeft (.appLeft (.appLeft (.lam (.lam
      (.appRight (.appLeft (.appLeft stepG))))))))
  exact ⟨_,_,a₁,a₂,by intro h; cases h⟩

theorem applyLayer {z a n : Tm} (c : Closed z) (d : Closed a) :
    Multi (layer z ⬝ a ⬝ n) (mode a n ⬝ (z ⬝ a ⬝ n)) := by
  let b := mode (var 1) (var 0) ⬝ (z ⬝ var 1 ⬝ var 0)
  have hz (σ) : subst σ z = z := substClosed c σ (by intros; omega)
  have ha (σ) : subst σ a = a := substClosed d σ (by intros; omega)
  have e : beta (subst (up (betaSub a)) b) n = mode a n ⬝ (z ⬝ a ⬝ n) := by
    simp only [b,mode,ident,swap,beta,subst,up,betaSub,shift_closed d,hz,ha]
    rfl
  rw [← e]
  exact .tail (.tail (.refl _) (.appLeft (.root _ _))) (.root _ _)

theorem modeZero {a n} (h : Multi (a ⬝ ident ⬝ n) (numeral 0)) :
    Multi (mode a n) ident :=
  Strategy.trans ((h.app (.refl _)).app (.refl _)) (Numerals.churchApply 0 _ _)

theorem modeOne {a n} (h : Multi (a ⬝ ident ⬝ n) (numeral 1)) :
    Multi (mode a n) swap :=
  .tail (Strategy.trans ((h.app (.refl _)).app (.refl _)) (Numerals.churchApply 1 _ _))
    (discard (by simp [Closed,ClosedAt,swap]) _)

theorem same {a n z} (c : Closed z) (d : Closed a) (h : Multi (mode a n) ident) :
    Multi (layer z ⬝ a ⬝ n) (z ⬝ a ⬝ n) :=
  .tail (Strategy.trans (applyLayer c d) (h.app (.refl _))) (.root (var 0) _)

theorem flipArgs {t x y} (c : Closed t) (d : Closed x) :
    Multi (swap ⬝ t ⬝ x ⬝ y) (t ⬝ y ⬝ x) := by
  let b := var 2 ⬝ var 0 ⬝ var 1
  let u := subst (up (up (betaSub t))) b
  have ht (σ) : subst σ t = t := substClosed c σ (by intros; omega)
  have hx (σ) : subst σ x = x := substClosed d σ (by intros; omega)
  have e : beta (subst (up (betaSub x)) u) y = t ⬝ y ⬝ x := by
    simp only [b,u,beta,subst,up,betaSub,shift_closed d,shift_closed c,ht,hx,show shift 1 (var 0) = var 1 from rfl]
  rw [← e]
  exact .tail (.tail (.tail (.refl _) (.appLeft (.appLeft (.root _ _))))
    (.appLeft (.root _ _))) (.root _ _)

theorem flip {a n x y} (d : Closed a) (c : Closed n) (e : Closed x)
    (h : Multi (mode a n) swap) :
    Multi (fork a n x y) (run a n ⬝ y ⬝ x) := by
  have k := Strategy.trans (applyLayer (n := n) gClosed d) (h.app (.refl _))
  exact Strategy.trans ((k.app (.refl _)).app (.refl _)) (flipArgs ⟨⟨gClosed,d⟩,c⟩ e)

theorem enroll {a n x y} (u : star a = a) (v : star n = n)
    (e : star x = x) (f : star y = y)
    (r : Multi (fork a n x y) (run a n ⬝ x ⬝ y)) :
    RecurrentTerm (fork a n x y) := by
  have i : Step (run a n ⬝ x ⬝ y) (fork a n x y) :=
    .appLeft (.appLeft (.appLeft (.appLeft stepG)))
  have j : RecurrentTerm (run a n ⬝ x ⬝ y) := by
    apply (certificate _).mpr
    change Multi (fork (star a) (star n) (star x) (star y)) _
    rwa [u,v,e,f]
  exact fun t p => .tail (j t (Strategy.trans (.tail (.refl _) i) p)) i

theorem recurrentFlip {a n x y} (d : Closed a) (c : Closed n) (ex : Closed x)
    (ey : Closed y) (u : star a = a) (v : star n = n)
    (e : star x = x) (f : star y = y) (h : Multi (mode a n) swap) :
    RecurrentTerm (fork a n x y) :=
  enroll u v e f (Strategy.trans (.tail (flip d c ex h)
    (.appLeft (.appLeft (.appLeft (.appLeft stepG))))) (flip d c ey h))

end FrontierResearch.Switch
