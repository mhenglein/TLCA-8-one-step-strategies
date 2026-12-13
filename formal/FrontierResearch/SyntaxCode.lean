import FrontierResearch.Binder
import FrontierResearch.Closed

/-! Numerical computation of capture-avoiding beta and its two traversals. -/
namespace FrontierResearch.Eff.C
open Beta Tm Diagonal ClosedVariants.Restricted
variable {σ : Type} {a k j : σ → Nat} {u v : σ → Tm}

theorem tmVar (h : C a j) : C a (fun x => var (j x)) :=
  ofCode _ (h.unary TreeCode.triple)

theorem tmLam (h : C a u) : C a (fun x => lam (u x)) :=
  ofCode _ (h.num.unary TreeCode.triple).succ

theorem tmApp (h : C a u) (g : C a v) : C a (fun x => app (u x) (v x)) :=
  ofCode _ ((h.pair g).num.unary TreeCode.triple).succ.succ

theorem tmSize (h : C a u) : C a (fun x => size (u x)) := by
  refine binder (fun _ _ => size) ?_ ?_ ?_ (const _ 0) h
  · intro δ b r k j _ _ _
    exact const _ 1
  · intro δ b r k t _ _ _ ih
    exact ih.succ
  · intro δ b r k t w _ _ _ _ ih jh
    exact (ih.add jh).succ

theorem closedAt (hk : C a k) (h : C a u) :
    C a (fun i => @decide _ (closedDec (k i) (u i))) := by
  refine binder (fun _ d t => @decide _ (closedDec d t)) ?_ ?_ ?_ hk h
  · intro δ b r d n _ hd hn
    exact hn.succ.le hd
  · intro δ b r d t _ _ _ ih
    exact ih
  · intro δ b r d t w _ _ _ _ ih jh
    refine (ih.and jh).congr ?_
    intro i
    letI := closedDec (d i) (t i)
    letI := closedDec (d i) (w i)
    letI := closedDec (d i) (app (t i) (w i))
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
    rfl

theorem tmShift (h : C a u) : C a (fun i => shift 1 (u i)) := by
  refine binder (fun _ => shiftAt 1) ?_ ?_ ?_ (const _ 0) h
  · intro δ b r d n _ hd hn
    exact ((hd.le hn).cond hn.succ.tmVar hn.tmVar).congr fun i => by simp [shiftAt]
  · intro δ b r d t _ _ _ ih
    exact ih.tmLam
  · intro δ b r d t w _ _ _ _ ih jh
    exact ih.tmApp jh

private def lifts (x : Tm) : Nat → Nat → Tm
  | 0 => betaSub x
  | d+1 => up (lifts x d)

private def raise (x : Tm) : Nat → Tm
  | 0 => x
  | n+1 => shift 1 (raise x n)

private theorem lifts_eq (x : Tm) (k i : Nat) :
    lifts x k i = if k ≤ i then raise (betaSub x (i-k)) k else var i := by
  induction k generalizing i with
  | zero => simp [lifts,raise]
  | succ k ih =>
    cases i with
    | zero => simp [lifts,up]
    | succ i =>
      simp only [lifts,up,ih,Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub,raise]
      split
      · rfl
      · simp [shift,shiftAt]

private theorem lifted (h : C a v) (hk : C a k) (hj : C a j) :
    C a (fun i => lifts (v i) (k i) (j i)) := by
  have m := hj.sub hk
  have base : C a (fun i => betaSub (v i) (j i - k i)) := by
    refine ((m.eq (const _ 0)).cond h m.pred.tmVar).congr ?_
    intro i
    cases j i - k i <;> simp [betaSub]
  let F i := raise (betaSub (v i) (j i - k i))
  have r : C a (fun i => F i (k i)) := by
    refine iter F base ?_ hk
    apply tmShift (u := fun z : σ × Nat => F z.1 z.2)
    exact ofCode _ (right.rebase right)
  exact ((hk.le hj).cond r hj.tmVar).congr fun i => by simp [lifts_eq,F]

theorem tmBeta (h : C a u) (g : C a v) : C a (fun i => beta (u i) (v i)) := by
  refine binder (fun i d => subst (lifts (v i) d)) ?_ ?_ ?_ (const _ 0) h
  · intro δ b r d n e hd hn
    exact lifted (g.onArgs (r := r) e) hd hn
  · intro δ b r d t _ _ _ ih
    exact ih.tmLam
  · intro δ b r d t w _ _ _ _ ih jh
    exact ih.tmApp jh


theorem rootList (h : C a u) (g : C a v) : C a (fun i => rootSteps (u i) (v i)) := by
  apply h.casesTm
  · intro δ r n _ e
    exact (const _ []).congr fun i => by rw [e i]; rfl
  · intro δ r t ht e
    exact ((ht.tmBeta (g.reindex r)).cons (const _ [])).congr fun i => by rw [e i]; rfl
  · intro δ r t w _ _ e
    exact (const _ []).congr fun i => by rw [e i]; rfl

theorem stepList (h : C a u) : C a (fun i => steps (u i)) := by
  refine binder (fun _ _ => steps) ?_ ?_ ?_ (const _ 0) h
  · intro δ b r d n _ _ _
    exact const _ []
  · intro δ b r d t _ _ _ ih
    exact ih.map (g := fun _ => lam) (arg b Tm).tmLam
  · intro δ b r d t w _ _ ht hw ih jh
    have z := arg b Tm
    have l := ih.map (g := fun i f => app f (w i)) (z.tmApp (hw.carry _))
    have p := jh.map (g := fun i => app (t i)) ((ht.carry _).tmApp z)
    exact ((ht.rootList hw).append l).append p

theorem develop (h : C a u) : C a (fun i => star (u i)) := by
  refine binder (fun _ _ => star) ?_ ?_ ?_ (const _ 0) h
  · intro δ b r d n _ _ hn
    exact hn.tmVar
  · intro δ b r d t _ _ _ ih
    exact ih.tmLam
  · intro δ b r d t w _ _ ht _ ih jh
    apply ht.casesTm
    · intro τ s n _ e
      exact ((ih.tmApp jh).reindex s).congr fun i => by rw [e i]; rfl
    · intro τ s y _ e
      have body : C (fun i => b (s i)) (fun i => star (y i)) := by
        apply ofCode
        exact (ih.num.div3.reindex s).congr fun i => by
          rw [e i]
          change (3*code (star (y i))+1)/3 = code (star (y i))
          omega
      exact (body.tmBeta (jh.reindex s)).congr fun i => by rw [e i]; rfl
    · intro τ s u v _ _ e
      exact ((ih.tmApp jh).reindex s).congr fun i => by rw [e i]; rfl

end FrontierResearch.Eff.C
