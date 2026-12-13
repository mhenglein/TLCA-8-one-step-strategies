import FrontierResearch.EndProbe

/-! The condition is used only to prove that the finite searches halt.
The tests, the schedule and the numerical evaluation take no oracle. -/
namespace FrontierResearch.Ends
open Beta Strategy Cofinal Protect Tail Block Eff Enumeration Strict
open StrictSchedule (either)
open Ray (stage targets)

variable {δ : Type} {a n k b : δ → Nat} {u v t : δ → Tm} {p : δ → Table Tm}

theorem jumpCode (hp : C a p) (hu : C a u) (hb : C a b) (hv : C a v) (hn : C a n) :
    C a (fun i => (jumpTest (p i) (u i) (b i) (v i)).test (n i)) := by
  apply (Covered.nums hn).any (g := fun i j =>
    (skipped (p i) (u i) (v i) j).test (n i) && (land (p i) (u i) (v i) (b i) j).test (n i))
  have j := C.arg a Nat
  exact (skippedCode (hp.carry _) (hu.carry _) (hv.carry _) j (hn.carry _)).and
    (landCode (hp.carry _) (hu.carry _) (hv.carry _) (hb.carry _) j (hn.carry _))

theorem fromCode (hp : C a p) (hu : C a u) (hb : C a b) (ht : C a t) (hn : C a n) :
    C a (fun i => (fromPoint (p i) (u i) (b i) (t i)).test (n i)) := by
  have f := (ballCode G dev ht ht.tmSize).all (g := fun i v =>
    (jumpTest (p i) (u i) (b i) v).test (n i))
    (jumpCode (hp.carry _) (hu.carry _) (hb.carry _) (C.arg a Tm) (hn.carry _))
  exact (togetherCode hp hu ht hn).and f

theorem windowCode (hp : C a p) (hu : C a u) (hb : C a b) (hn : C a n) :
    C a (fun i => (windowTest (p i) (u i) (b i)).test (n i)) := by
  apply (ballCode G dev hu hb).all (g := fun i t =>
    (fromPoint (p i) (u i) (b i) t).test (n i))
  exact fromCode (hp.carry _) (hu.carry _) (hb.carry _) (C.arg a Tm) (hn.carry _)

theorem keyCode (hp : C a p) (hu : C a u) (hn : C a n) :
    C a (fun i => (keyTest (p i) (u i)).test (n i)) := by
  have f := (Covered.nums hn).any (g := fun i b => (windowTest (p i) (u i) b).test (n i))
    (windowCode (hp.carry _) (hu.carry _) (C.arg a Nat) (hn.carry _))
  exact (anchorCode hp hu hn).and f

theorem testCode (hp : C a p) (hn : C a n) :
    C a (fun i => (test (p i)).test (n i)) := by
  apply hp.all (g := fun i e => (keyTest (p i) e.1).test (n i))
  exact keyCode (hp.carry _) (C.arg a (Tm × Tm)).fst (hn.carry _)

theorem program (c : EscapeCondition) :
    ∃ f, EffectiveStrategy f ∧ Legal f ∧ Catches f ∧
      ∀ x y, Converts x y → Intersect f x y := by
  have check : StrictSchedule.Checks (rule c) := ⟨testCode,fun _ _ => C.const _ false⟩
  obtain ⟨f,h,l,s,r⟩ := StrictSchedule.runRule (rule c) check dev
    Covered.termsCover TreeCode.onto
  refine ⟨f,h,?_,?_,?_⟩
  · intro x
    rcases l x with ⟨e,t⟩|e
    · change steps x = [] at e
      exact .inl ⟨fun y hy => List.not_mem_nil (e ▸ (mem_steps_iff_step _ _).mpr hy),t⟩
    exact .inr (Ray.single e)
  · intro x y e
    obtain ⟨i,m⟩ := s x y (toPath e)
    exact ⟨i,ofPath m⟩
  intro x y e
  obtain ⟨w,j,k⟩ := joined e
  exact (r x y ⟨w,toPath j,toPath k⟩).resolve_right id

theorem sufficient (c : EscapeCondition) : ProtectBeta.Goal :=
  let ⟨f,h,l,_,r⟩ := program c; ⟨f,h,l,r⟩

end FrontierResearch.Ends
