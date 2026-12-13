import FrontierResearch.ClockCover

/-! All tests and both branches of the dispatcher are numerical
programs. The universal behavior of the product plan is used in
the proof, never as an input to the branch test. -/
namespace FrontierResearch.Clock
open Beta Tm Strategy Strict Eff

theorem appsCode : C code apps := by
  refine C.binder (fun _ _ => apps) ?_ ?_ ?_ (C.const _ 0) (C.id Tm)
  · intro δ b r k j _ _ _
    exact C.const _ 0
  · intro δ b r k t _ _ _ ih
    exact ih
  intro δ b r k t u _ _ _ _ ih jh
  exact (ih.add jh).succ

theorem rootCode : C code root := by
  apply (C.id Tm).casesTm
  · intro δ r i h e
    exact h.tmVar.congr fun j => by rw [e j]; rfl
  · intro δ r u h e
    exact h.tmLam.congr fun j => by rw [e j]; rfl
  intro δ r u v h k e
  apply h.casesTm
  · intro τ s m a d
    exact (a.tmVar.tmApp (k.reindex s)).congr fun j => by rw [e,d]; rfl
  · intro τ s m a d
    exact (a.tmBeta (k.reindex s)).congr fun j => by rw [e,d]; rfl
  intro τ s m n a b d
  exact ((a.tmApp b).tmApp (k.reindex s)).congr fun j => by rw [e,d]; rfl

theorem resetCode : C code reset :=
  ((((appsCode.eval rootCode).succ.eq appsCode).cond rootCode (C.id Tm))).congr
    fun t => by simp [reset]

theorem acceptsCode : C code accepts :=
  (C.orbit resetCode (C.id Tm) appsCode).eq (C.const _ G)

theorem firstCode : C code first := by
  apply (C.id Tm).casesTm
  · intro δ r i h e
    exact h.tmVar.congr fun j => by rw [e j]; rfl
  · intro δ r u h e
    exact h.tmLam.congr fun j => by rw [e j]; rfl
  intro δ r u v h _ e
  exact h.congr fun j => by rw [e j]; rfl

theorem lastCode : C code last := by
  apply (C.id Tm).casesTm
  · intro δ r i h e
    exact h.tmVar.congr fun j => by rw [e j]; rfl
  · intro δ r u h e
    exact h.tmLam.congr fun j => by rw [e j]; rfl
  intro δ r u v _ h e
  exact h.congr fun j => by rw [e j]; rfl

variable {δ : Type} {b : δ → Nat} {c x : δ → Tm} {s : δ → State}

theorem tagCode (hc : C b c) (hx : C b x) :
    C b (fun i => tag (c i) (x i)) :=
  (((C.const _ (var 0)).tmApp hc).tmApp hx).tmLam

theorem packCode (hs : C b s) : C b (fun i => pack (s i)) :=
  tagCode (tickCode hs.snd) hs.fst

theorem onTagCode (p : Engine) (hc : C b c) (hx : C b x) :
    C b (fun i => onTag p (c i) (x i)) := by
  have k := readCode.eval hc
  have m := hc.eq (tickCode k)
  exact (m.cond (packCode (p.effective.eval (hx.pair k)))
    (tagCode (resetCode.eval hc) hx)).congr fun i => by simp [onTag]

theorem effective (p : Engine) : EffectiveStrategy (run p) := by
  have c : C code clock := lastCode.eval (firstCode.eval Proper.bodyCode)
  have x : C code value := lastCode.eval Proper.bodyCode
  have a : C code active := ((C.id Tm).eq (tagCode c x)).and (acceptsCode.eval c)
  exact effective_iff.mpr (a.cond (onTagCode p c x) (effective_iff.mp p.program))

theorem improve (f : Tm → Tm) (a : EffectiveStrategy f) (l : Legal f) (c : Catches f) :
    ∃ g, EffectiveStrategy g ∧ Legal g ∧ Catches g ∧
      (∀ x y, Tagged x → Converts x y → Intersect g x y) ∧
      ∀ x, ¬ Tagged x → ∀ i, Cofinal.System.iterate g x i = Cofinal.System.iterate f x i := by
  obtain ⟨h⟩ := possible
  let p : Engine := ⟨h,⟨f,l,c⟩,a⟩
  exact ⟨run p,effective p,legal p,catches p,fun _ _ => covers p,
    fun x n => agrees p (fun u => n ((entry p).mp u))⟩

end FrontierResearch.Clock
