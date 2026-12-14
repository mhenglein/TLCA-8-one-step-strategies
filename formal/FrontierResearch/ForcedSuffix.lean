import FrontierResearch.ForcedAvoid

/-! The last m+2 sources have no contraction other than the displayed weak head step. None is a root redex. -/
namespace FrontierResearch.Forced
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
open Ray (stage)
open Root (Member)
open Diagonal (size Closed ClosedAt)
open Delay (constSub anyScope)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v w a b t f g : Tm} {n m k i j : Nat} {l d : List Tm}

open Marker (Rooted)

inductive Suffix (f : Tm) : Nat → Tm → Prop where
  | done : Suffix f 0 f
  | step {u v : Tm} {k : Nat} (h : ¬ Rooted u) (e : Sole u v) (s : Suffix f k v) :
      Suffix f (k+1) u

theorem Suffix.blocks (h : Suffix f k u) (p : Rooted t) (i : t ≠ f)
    (r : Avoid [f] u t) : False := by
  induction h with
  | done =>
    cases r with
    | nil => exact i rfl
    | cons e => exact e.2 (.head _)
  | step a e _ ih =>
    cases r with
    | nil => exact a p
    | cons g r =>
      cases e.only (Ray.single g.1)
      exact ih r

theorem internal (h : Rooted f) (p : Path Inner f t) : Rooted t := by
  induction p with
  | nil => exact h
  | cons g _ ih =>
    apply ih
    obtain ⟨b,a,rfl⟩ := h
    cases g with
    | right => exact ⟨_,_,rfl⟩
    | left e => cases e; exact ⟨_,_,rfl⟩

theorem notRoot (m i) : ¬ Rooted (U m i ⬝ K m) := by
  rintro ⟨b,a,e⟩
  cases e

theorem forced (m i) : Suffix (hit m) (i+1) (U m i ⬝ K m) := by
  induction i with
  | zero => exact .step (notRoot _ _) ((final m).left (normalK m)) .done
  | succ i ih => exact .step (notRoot _ _) ((earlier m i).left (normalK m)) ih

def depth : Tm → Nat
  | app f _ => depth f + 1
  | _ => 0

theorem baseDepth (m i) : depth (U m i) = i+1 := by
  suffices ∀ j, depth (push (binders i (core m)) (R m) j) = j from this _
  intro j
  induction j with
  | zero => cases i <;> rfl
  | succ j ih => exact congrArg Nat.succ ih

theorem distinct (m n) : layers m n (U m (m+1)) ≠ B m := by
  cases n with
  | zero =>
    intro h
    change U m (m+1) = U m (m+2) at h
    have e := congrArg depth h
    rw [baseDepth,baseDepth] at e
    omega
  | succ => intro h; cases h

def source (m) := U m (m+1) ⬝ K m

theorem approach (m n) : Origins.Along [hit m] (point m n (m+1)) (source m) := by
  have p (j) : Origins.Along [hit m] (layers m j (U m (m+1)) ⬝ K m) (source m) := by
    induction j with
    | zero => exact .nil _
    | succ j ih =>
      refine .cons ⟨peelE m (closedLayers (closedU _ _) m j),?_⟩
        (((runQ _ _ _).map fun _ _ e => ⟨e.1,fun h => e.2.2 (List.mem_singleton.mp h)⟩).trans ih)
      intro i
      have h := List.mem_singleton.mp i
      exact distinct m j (app.inj (lam.inj (app.inj h).1)).2
  exact p (n+1)

end FrontierResearch.Forced
