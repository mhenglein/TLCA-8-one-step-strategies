import FrontierResearch.LayersLift

/-! The unlabelled result of the first k greedy rounds depends only
on the budgets capped at k. This gives synchronous projection of
each intermediate stage, even though the full budgets may be larger. -/
namespace FrontierResearch.Layers
open Beta FrontierResearch.Layers.LT
variable {n k : Nat} {t u : Credit}

theorem clip_min (k : Nat) : Hom min min (min k) := by
  intro a b
  omega

theorem clip_contract (k d q : Nat) (b a : Credit) :
    clip k (contract min Nat.pred d q b a) =
      contract min (fun _ => min k (Nat.pred q)) (min k d) 0 (clip k b) (clip k a) := by
  have h := fn_contract (ν := Nat.pred) (q := q)
    (ω := fun _ => min k (Nat.pred q)) (clip_min k) rfl d b a
  exact h

theorem clip_greedy (k : Nat) (t : Credit) :
    clip k (greedy (clip (k+1) t)) = clip k (greedy t) := by
  have e (x : Nat) : min k (min (k+1) x) = min k x := by omega
  induction t with
  | var q i => exact congrArg (fun j => LT.var j i) (e q)
  | lam q b ih => have r := congr (congrArg LT.lam (e q)) ih; exact r
  | app d f a ih jh =>
    cases f with
    | var | app =>
      have r := congr (congr (congrArg LT.app (e d)) ih) jh; exact r
    | lam q b =>
      cases q with
      | zero => have r := congr (congr (congrArg LT.app (e d)) ih) jh; exact r
      | succ q =>
        have i : clip k (greedy (clip (k+1) b)) = clip k (greedy b) :=
          (LT.lam.inj ih).2
        change clip k (greedy (.app (min (k+1) d) (.lam (min (k+1) (q+1))
          (clip (k+1) b)) (clip (k+1) a))) = _
        rw [Perm.root,Perm.root,if_pos (by omega),if_pos (by omega)]
        rw [clip_contract,clip_contract k d,e,i,jh]
        have h : min k (Nat.pred (min (k+1) (q+1))) = min k (Nat.pred (q+1)) := by
          rw [show min (k+1) (q+1) = min k q + 1 by omega]; simp
        rw [h]

theorem clip_advance (k : Nat) (t : Credit) :
    clip k (advance (clip k t)) = clip k (advance t) := by
  have e : inc (clip k t) = clip (k+1) (inc t) := by
    unfold inc clip
    rw [fn_fn,fn_fn]
    congr 1
    funext i
    omega
  unfold advance
  rw [e,clip_greedy]

theorem clipped (k : Nat) (t : Credit) : depth k (clip k t) := by
  rw [depth,clip,every_fn]
  exact every_true t _ (fun q => Nat.min_le_left _ _)

theorem run_eq (h : clip k t = clip k u) :
    (rep greedy t k).erase = (rep greedy u k).erase := by
  induction k generalizing t u with
  | zero =>
    have e := congrArg LT.erase h
    simpa only [clip,erase_fn,rep] using e
  | succ k ih =>
    rw [rep_succ,rep_succ _ u]
    apply ih
    rw [← clip_greedy k t,h,clip_greedy]

theorem run_clip (t : Credit) (k : Nat) :
    (rep greedy (clip k t) k).erase = (rep greedy t k).erase := by
  apply run_eq
  unfold clip
  rw [fn_fn]
  congr 1
  funext i
  omega

theorem project (t : Credit) (k : Nat) :
    (rep greedy (advance t) k).erase = star (rep greedy t k).erase := by
  rw [← run_eq (clip_advance k t),run_advance (clipped k t),advance_erase,run_clip]

theorem project_many (t : Credit) (k n : Nat) :
    (rep greedy (rep advance t n) k).erase = Ray.stage (rep greedy t k).erase n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,project,ih]
    rfl

end FrontierResearch.Layers
