import FrontierResearch.RotorScope
import FrontierResearch.Slot

/-! Deciding conversion on closed fixed points is equivalent to
the periodic search bound. Both imply the contraction-only goal.
Neither direction assumes the strategy implies the bound. -/
namespace FrontierResearch.Rotor
open Beta Tm Strategy Proper Diagonal Ray Block Slot
variable {a f x y : Tm} {k p : Nat}

theorem pushFrame (n : Nat) (g : Frame x k f) (h : Frame x k a) :
    Frame x k (push n f a) := by
  induction n generalizing k f a with
  | zero => exact .app g h
  | succ n ih => exact .lam (ih (.app g.shift (.var (Nat.zero_lt_succ _))) h.shift)

theorem packedFrame (p : Nat) (h : Closed x) : Frame x 0 (pack x p) := by
  suffices ∀ j n, Frame x 0 (build (base p) n (phases x j)) from this (p+1) 0
  intro j n
  induction j generalizing n with
  | zero => exact .ofClosed (baseScope _)
  | succ j ih =>
    exact pushFrame n (ih (n+1)) (.marker (stageScope h j) (ofPath (develops x j)))

theorem faithful (c : Closed x) (d : Closed y) (h : Period x p) :
    Converts (pack x p) (pack y p) ↔ Converts x y := by
  have r := (DirectedBeta.certificate (pack x p)).mpr (by rw [fixed h]; exact .refl _)
  exact ⟨Slot.reflect (packedFrame p c) (packedFrame p d) r (exposed x p),preserve p⟩

theorem reduction {l} (h : Period x k) (g : Period y l) :
    let n := need x + need y
    let j := common k l
    Static (wrapAll x n j) ∧ Static (wrapAll y n j) ∧
      (Converts (wrapAll x n j) (wrapAll y n j) ↔ Converts x y) := by
  have a := Nat.le_add_right (need x) (need y)
  have b := Nat.le_add_left (need y) (need x)
  obtain ⟨r,s⟩ := synchronize h g
  refine ⟨valid _ a r,valid _ b s,?_⟩
  exact (closeConv 1).trans ((faithful (scope a) (scope b) (closePeriod _ r)).trans (closeConv _))

variable {t : Test}

theorem answers (c : Correct t) {l} (h : Period x k) (g : Period y l) :
    compareAt t x y k l = true ↔ Converts x y := by
  obtain ⟨a,b,e⟩ := reduction h g
  exact (c _ _ a b).trans e

theorem exactWarnings (c : Correct t) : Covers (warns t) ∧ Phase.Exact (warns t) := by
  constructor
  · rintro u v ⟨i,p⟩ ⟨j,q⟩ h
    exact ⟨i,j,p,q,Bool.eq_false_iff.mpr fun e => h (join.mpr ((answers c p q).mp e))⟩
  rintro u v _ _ ⟨i,j,p,q,w⟩ h
  exact Bool.eq_false_iff.mp w ((answers c p q).mpr (join.mp h))

theorem equivalence : Comparison ↔ ∃ r, Phase.Computed r ∧ Phase.Complete r := by
  constructor
  · rintro ⟨t,c,h⟩
    exact Phase.equivalence.mp ⟨_,⟨detector c⟩,exactWarnings h⟩
  rintro ⟨_,c,h⟩
  exact ofRadius c h

theorem sufficient (h : Comparison) : ProtectBeta.Goal := by
  obtain ⟨_,c,e⟩ := equivalence.mp h
  exact Phase.sufficient c e

end FrontierResearch.Rotor
