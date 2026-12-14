import FrontierResearch.TransientNames

/-! Numerical programs for the finite lists and substitution. -/
namespace FrontierResearch.Transient
open Beta Tm Strategy Cofinal Protect Block Eff Ends Ends.Seal
open Diagonal (ClosedAt Closed size)
open Ends.Root (Member)
open Tail (G)
open Ray (stage develops)
open Proper (need least)

variable {x y z u v t w m : Tm} {k n i j r : Nat}

variable {σ : Type} {a k n r : σ → Nat} {t : σ → Tm}

theorem liftsCode (hk : C a k) (ht : C a t) :
    C a (fun i => lifts (k i) (t i)) := by
  refine C.binder (fun _ => lifts) ?_ ?_ ?_ hk ht
  · intro δ b f j d _ h hd
    exact h.tmVar.cons (hd.tmVar.cons (C.const _ []))
  · intro δ b f j u _ h _ ih
    exact h.tmVar.cons (ih.map (g := fun _ => lam) (C.arg b Tm).tmLam)
  intro δ b f j u v _ h _ _ ih jh
  apply h.tmVar.cons
  apply ih.flatMap (g := fun i x => (lifts (j i) (v i)).map (app x))
  exact (jh.carry _).map (g := fun i => app i.2)
    (((C.arg b Tm).carry _).tmApp (C.arg _ Tm))

theorem tagCode (hn : C a n) : C a (fun i => tag (n i)) := by
  apply C.loop stack hn.succ
  intro δ b j _ h
  exact (C.const _ Controls.omega).tmApp h

theorem fillCode (hk : C a k) (hn : C a n) (ht : C a t) :
    C a (fun i => fill (k i) (tag (n i)) (t i)) := by
  refine C.binder (fun i j => fill j (tag (n i))) ?_ ?_ ?_ hk ht
  · intro δ b f j d e h hd
    exact (hd.eq h).cond (tagCode (hn.onArgs e)) hd.tmVar |>.congr
      fun i => by simp [fill,subst,put]
  · intro δ b f j u _ _ _ ih
    exact ih.tmLam.congr fun i => (binds (inert _).1 _ _).symm
  intro δ b f j u v _ _ _ _ ih jh
  exact ih.tmApp jh

theorem needCode (ht : C a t) : C a (fun i => need (t i)) :=
  (Proper.needCode.reindex t).rebase ht.num

theorem boundCode (ht : C a t) (hk : C a k) (hr : C a r) :
    C a (fun i => bound (t i) (k i) (r i)) := by
  have s := (liftsCode hk ht).foldr (g := fun i _ b => b + (r i + 1)) (C.const _ 0)
    ((C.arg a (Tm × Nat)).snd.add (hr.succ.carry _))
  apply s.congr
  intro i
  unfold bound
  induction lifts (k i) (t i) with
  | nil => exact (Nat.zero_mul _).symm
  | cons _ _ h => rw [List.foldr_cons,h,List.length_cons,Nat.succ_mul]

theorem checkCode (ht : C a t) (hk : C a k) (hr : C a r) (hn : C a n) :
    C a (fun i => check (t i) (k i) (r i) (n i)) := by
  have w := C.arg a Tm
  have b := C.orbit syntaxOps.star w ((boundCode ht hk hr).carry _)
  have f := fillCode (hk.carry _) (hn.carry _) w
  apply (liftsCode hk ht).all (g := fun i v =>
    !(decide (fill (k i) (tag (n i)) v = t i)) ||
      decide (need (stage v (bound (t i) (k i) (r i))) ≤ k i))
  exact (f.eq (ht.carry _)).not.or ((needCode b).le (hk.carry _))

end FrontierResearch.Transient
