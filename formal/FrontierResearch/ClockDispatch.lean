import FrontierResearch.ClockReset

/-! The dispatcher is a function of syntax alone. Off the recognized
region use any cofinal strategy. Inside, first restore a
valid phase and then follow the one-step product strategy. -/
namespace FrontierResearch.Clock
open Beta Tm Strategy Strict Cofinal Eff

structure Engine extends Plan where
  fallback : Tail.Guide
  program : EffectiveStrategy fallback.f

def pack (s : State) := tag (tick s.2) s.1

def first : Tm → Tm
  | app t _ => t
  | t => t

def last : Tm → Tm
  | app _ u => u
  | t => t

def clock (t) := last (first (Proper.body t))
def value (t) := last (Proper.body t)

def active (t : Tm) := decide (t = tag (clock t) (value t)) && accepts (clock t)
def onTag (p : Engine) (c x : Tm) :=
  if c = tick (read c) then pack (p.f (x,read c)) else tag (reset c) x
def run (p : Engine) (t : Tm) := if active t then onTag p (clock t) (value t) else p.fallback.f t

variable (p : Engine) {c x y t : Tm} {s : State}

theorem activeTag (m : accepts c) : active (tag c x) := by
  change (decide (tag c x = tag c x) && accepts c) = true
  simp [m]

theorem atTag (m : accepts c) (x) : run p (tag c x) = onTag p c x :=
  if_pos (activeTag m)

theorem simulates (s : State) : run p (pack s) = pack (p.f s) := by
  rw [pack,atTag p (acceptsAll (start _)),onTag,recognize,if_pos rfl]

theorem point (s : State) (n) :
    System.iterate (run p) (pack s) n = pack (System.iterate p.f s n) := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [System.iterate,ih,simulates]; rfl

theorem tickStep (s : State) : Step (pack s) (pack (p.f s)) := by
  unfold pack
  rcases (moves _ _).mp (p.legal s) with ⟨v,k⟩|⟨v,k⟩
  · rw [v,k]; exact left _ (advance _)
  rw [k]; exact right _ v

theorem off {c : Tm} (n : c ≠ tick (read c)) : c ≠ G := by
  intro g
  subst c
  exact n rfl

theorem step (m : accepts c) (x) : Step (tag c x) (onTag p c x) := by
  unfold onTag
  split
  · rename_i eq
    exact (congrArg (fun k => Step (tag k x) (pack (p.f (x,read c)))) eq).mpr
      (tickStep p (x,read c))
  · rename_i ne
    exact left _ (certified m (off ne)).1

theorem legal : Legal (run p) := by
  intro t
  by_cases e : active t
  · have b := Bool.and_eq_true_iff.mp e
    have z := of_decide_eq_true b.1
    rw [run,if_pos e]
    exact .inr ((congrArg (fun u => Step u (onTag p (clock t) (value t))) z).mpr
      (step p b.2 _))
  rw [run,if_neg e]
  exact p.fallback.legal t

theorem restore {c : Tm} (m : accepts c) (x) :
    ∃ i k, System.iterate (run p) (tag c x) i = pack (x,k) := by
  by_cases a : c = tick (read c)
  · exact ⟨0,read c,congrArg (fun u => tag u x) a⟩
  have b := certified m (off a)
  obtain ⟨i,k,j⟩ := restore b.2.2 x
  have d : run p (tag c x) = tag (reset c) x := by rw [atTag p m,onTag,if_neg a]
  refine ⟨1+i,k,?_⟩
  rw [RedirectCore.iterate_add]
  change System.iterate (run p) (run p (tag c x)) i = _
  rw [d,j]
termination_by apps c
decreasing_by have := b.2.1; omega

end FrontierResearch.Clock
