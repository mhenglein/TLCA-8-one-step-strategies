import FrontierResearch.SwitchCore

/-! A finite beta derivation only sees a finite unfolding. In the
identity mode this rules out a head lambda, including after reduction
under a binder or copying the recursive call by substitution. -/
namespace FrontierResearch.Switch
open Beta Tm Diagonal Strategy Enumeration
local infixl:70 " ⬝ " => Tm.app

def approx : Nat → Tm
  | 0 => lam (lam Controls.omega)
  | k+1 => layer (approx k)

theorem closedApprox (k) : Closed (approx k) := by
  induction k with
  | zero => simp [approx,Controls.omega,Residual.loop,Residual.erase,Residual.delta,Closed,ClosedAt]
  | succ _ ih => exact closedLayer ih

/-- Each marked G stands for an independently chosen sufficiently
deep approximation. After substitution their occurrences may multiply. -/
inductive Frame (k : Nat) : Tm → Tm → Prop
  | var (i) : Frame k (.var i) (.var i)
  | ap {f g a b} : Frame k f g → Frame k a b → Frame k (f ⬝ a) (g ⬝ b)
  | abs {u v} : Frame k u v → Frame k (lam u) (lam v)
  | call (m) : k ≤ m → Frame k G (approx m)

variable {k : Nat} {u v w : Tm}

theorem Frame.identical (k u) : Frame k u u := by
  induction u with
  | var => exact .var _
  | app _ _ a b => exact .ap a b
  | lam _ a => exact .abs a

theorem Frame.lower (h : Frame (k+1) u v) : Frame k u v := by
  induction h with
  | var => exact .var _
  | ap _ _ a b => exact .ap a b
  | abs _ a => exact .abs a
  | call _ l => exact .call _ (Nat.le_of_succ_le l)

theorem Frame.rename (h : Frame k u v) (r : Nat → Nat) :
    Frame k (ren r u) (ren r v) := by
  induction h generalizing r with
  | var => exact .var _
  | ap _ _ a b => exact .ap (a r) (b r)
  | abs _ a => exact .abs (a _)
  | call m l =>
    have e {t} (c : Closed t) : ren r t = t := by
      rw [← sid (ren r t),sr]
      exact substClosed c _ (by intros; omega)
    rw [e gClosed,e (closedApprox _)]
    exact .call _ l

theorem Frame.replace (h : Frame k u v) {σ τ : Nat → Tm}
    (p : ∀ i, Frame k (σ i) (τ i)) : Frame k (subst σ u) (subst τ v) := by
  induction h generalizing σ τ with
  | var => exact p _
  | ap _ _ a b => exact .ap (a p) (b p)
  | abs _ a =>
    apply Frame.abs
    apply a
    intro i
    cases i with
    | zero => exact .var _
    | succ i =>
      simp only [up,shift_eq]
      exact (p i).rename _
  | call m l =>
    rw [substClosed gClosed σ (by intros; omega),substClosed (closedApprox m) τ (by intros; omega)]
    exact .call _ l

theorem Frame.step (h : Frame (k+1) u v) (e : Step u w) :
    ∃ t, Multi v t ∧ Frame k w t := by
  induction h generalizing w with
  | var => cases e
  | abs _ a =>
    cases e with
    | lam r =>
      obtain ⟨t,s,p⟩ := a r
      exact ⟨_,s.lam,.abs p⟩
  | ap f x a b =>
    cases e with
    | appLeft r =>
      obtain ⟨t,s,p⟩ := a r
      exact ⟨_,s.app (.refl _),.ap p x.lower⟩
    | appRight r =>
      obtain ⟨t,s,p⟩ := b r
      exact ⟨_,(Multi.refl _).app s,.ap f.lower p⟩
    | root =>
      cases f with
      | abs j =>
        refine ⟨_,.tail (.refl _) (.root _ _),j.lower.replace (σ := betaSub _) (τ := betaSub _) ?_⟩
        intro i
        cases i with
        | zero => exact x.lower
        | succ => exact .var _
  | call m l =>
    have e' := (mem_steps_iff_step _ _).mpr e
    rw [onlyG] at e'
    obtain rfl := List.mem_singleton.mp e'
    cases m with
    | zero => omega
    | succ m =>
      exact ⟨_,.refl _,.abs (.abs (.ap (.identical _ _)
        (.ap (.ap (.call m (Nat.le_of_succ_le_succ l)) (.var _)) (.var _))))⟩

theorem prefixLift (e : Multi u w) :
    ∃ n, ∀ v k, Frame (k+n) u v → ∃ t, Multi v t ∧ Frame k w t := by
  induction e with
  | refl => exact ⟨0,fun _ _ h => ⟨_,.refl _,h⟩⟩
  | tail _ s ih =>
    obtain ⟨n,l⟩ := ih
    refine ⟨n+1,fun v k h => ?_⟩
    obtain ⟨t,r,b⟩ := l v (k+1) (by rw [show k+1+n = k+(n+1) by omega]; exact h)
    obtain ⟨j,p,a⟩ := b.step s
    exact ⟨_,Strategy.trans r p,a⟩

theorem collapses {a n} (d : Closed a) (h : Multi (mode a n) ident) (k) :
    Multi (approx k ⬝ a ⬝ n) Controls.omega := by
  induction k with
  | zero =>
    have c : Closed Controls.omega := by
      simp [Controls.omega,Residual.loop,Residual.erase,Residual.delta,Closed,ClosedAt]
    exact .tail (.tail (.refl _) (.appLeft (Diagonal.discard (x := lam Controls.omega) (weaken c) a))) (discard c n)
  | succ k ih => exact Strategy.trans (same (closedApprox k) d h) ih

theorem opaqueRun {a n b} (d : Closed a) (h : Multi (mode a n) ident)
    (e : Multi (run a n) (lam b)) : False := by
  obtain ⟨k,f⟩ := prefixLift e
  obtain ⟨t,p,m⟩ := f _ 0 (.ap (.ap (.call k (by omega)) (.identical _ _)) (.identical _ _))
  cases m with
  | abs j =>
    obtain ⟨z,r,s⟩ := betaSystem.join (toPath p) (toPath (collapses d h k))
    obtain ⟨w,eq,_⟩ := unLam (ofPath r)
    have only : z = Controls.omega := by
      have i := ofPath s
      clear eq r s
      induction i with
      | refl => rfl
      | tail _ step ih =>
        subst_vars
        exact List.mem_singleton.mp ((mem_steps_iff_step _ _).mpr step :
          _ ∈ [Controls.omega])
    rw [only] at eq
    cases eq

end FrontierResearch.Switch
