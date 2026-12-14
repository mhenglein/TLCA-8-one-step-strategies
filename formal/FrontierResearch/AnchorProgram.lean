import FrontierResearch.AnchorExtend

/-! The test uses only positive evidence. Class membership, uniqueness
and the escape condition are absent from the numerical search. -/
namespace FrontierResearch.Anchors
open Beta Strategy Cofinal Protect Tail Block DirectedReturn
open Ray (stage targets Repeats develops)

variable {p q : Table Tm} {x y z u v w t : Tm} {A : Tm → Prop}

open Eff Enumeration Strict
open StrictSchedule (either)

structure Recognizer (A : Tm → Prop) where
  check : ∀ t, Probe (A t)
  code : ∀ {δ : Type} {a n : δ → Nat} {u : δ → Tm}, C a u → C a n →
    C a (fun i => (check (u i)).test (n i))

variable (d : Recognizer A)

def probe (p : Table Tm) (u : Tm) : Probe (Entry A p u) :=
  either (Ends.keyTest p u)
    (Probe.someOf (p := fun t => Periodic t ∧ A t ∧ Share (Fixed p) u t) syntaxCover
      fun t => (periodTest t).both ((d.check t).both (shareTest p u t)))

def test (p : Table Tm) : Probe (Good A p) :=
  Probe.every (p := fun e : Tm × Tm => Entry A p e.1) p fun e => probe d p e.1

def rule (c : Unique A) (f : CoversFailures A) : StrictSchedule.Rule G where
  good := Good A
  skip _ := False
  check := test d
  except _ := Probe.check False
  start := by simp [Good]
  extend := by
    intro p x y h s a e
    obtain ⟨q,k,v,r⟩ := extend c f h s a e
    exact ⟨q,k,v,.inl r⟩

section
variable {δ : Type} {a n : δ → Nat} {u : δ → Tm} {p : δ → Table Tm}

theorem probeCode (hp : C a p) (hu : C a u) (hn : C a n) :
    C a (fun i => (probe d (p i) (u i)).test (n i)) := by
  have t := C.arg a Tm
  have k := hn.carry Tm
  have g := (Covered.termsCover hn).any (g := fun i v =>
    (periodTest v).test (n i) &&
    ((d.check v).test (n i) && (shareTest (p i) (u i) v).test (n i)))
    ((periodCode t k).and ((d.code t k).and (shareCode (hp.carry _) (hu.carry _) t k)))
  exact (Ends.keyCode hp hu hn).or g

theorem testCode (hp : C a p) (hn : C a n) :
    C a (fun i => (test d (p i)).test (n i)) := by
  apply hp.all (g := fun i e => (probe d (p i) e.1).test (n i))
  exact probeCode d (hp.carry _) (C.arg a (Tm × Tm)).fst (hn.carry _)
end

include d in
theorem program (c : Unique A) (b : CoversFailures A) :
    ∃ f, EffectiveStrategy f ∧ Legal f ∧ Catches f ∧
      ∀ x y, Converts x y → Intersect f x y := by
  have check : StrictSchedule.Checks (rule d c b) := ⟨testCode d,fun _ _ => C.const _ false⟩
  obtain ⟨f,h,l,s,r⟩ := StrictSchedule.runRule (rule d c b) check dev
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

include d in
theorem sufficient (c : Unique A) (b : CoversFailures A) : ProtectBeta.Goal :=
  let ⟨f,h,l,_,r⟩ := program d c b; ⟨f,h,l,r⟩

end FrontierResearch.Anchors
