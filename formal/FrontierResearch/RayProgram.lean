import FrontierResearch.RayExtension

/-! The finite tester only asks for positive certificates. No call
decides whether a development sequence will keep producing new terms. -/
namespace FrontierResearch.Ray
open Beta Strategy Cofinal Protect Tail Eff Enumeration Strict

def repeatTest (x : Tm) : Probe (Repeats x) :=
  Probe.someOf (p := fun i => ∃ j, stage x (i+(j+1)) = stage x i) Covered.naturals fun i =>
    Probe.someOf (p := fun j => stage x (i+(j+1)) = stage x i) Covered.naturals fun j =>
      Probe.check (stage x (i+(j+1)) = stage x i)

def demandTest (p : Table Tm) (x : Tm) : Probe (Demand p x) :=
  Probe.every (p := fun z => ∃ i, Route p x (stage z i)) (targets x) fun z =>
    Probe.someOf (p := fun i => Route p x (stage z i)) Covered.naturals fun i =>
      paths syntaxCover (G.Allows p) x (stage z i)

def test (p : Table Tm) : Probe (Good p) :=
  Probe.every (p := fun (e : Tm × Tm) => Repeats e.1 ∨ Demand p e.1) p fun e =>
    StrictSchedule.either (repeatTest e.1) (demandTest p e.1)

def rule : StrictSchedule.Rule G where
  good := Good
  skip := Repeats
  check := test
  except := repeatTest
  start := by simp [Good]
  extend := extend

variable {δ : Type} {a n : δ → Nat} {u : δ → Tm} {p : δ → Table Tm}

theorem repeatCode (hu : C a u) (hn : C a n) :
    C a (fun i => (repeatTest (u i)).test (n i)) := by
  let t i j k := decide (stage (u i) (j+(k+1)) = stage (u i) j)
  have j := (C.arg a Nat).carry Nat
  have k := C.arg (extra a Nat) Nat
  have h := (hu.carry Nat).carry Nat
  exact (Covered.nums hn).any (g := fun i j => (Covered.naturals.atDepth (n i)).any (t i j))
    ((Covered.nums (hn.carry Nat)).any (g := fun z => t z.1 z.2)
      ((C.orbit syntaxOps.star h (j.add k.succ)).eq (C.orbit syntaxOps.star h j)))

theorem demandCode (hp : C a p) (hu : C a u) (hn : C a n) :
    C a (fun i => (demandTest (p i) (u i)).test (n i)) := by
  apply (ballCode G dev hu hu.tmSize).all (g := fun i z =>
    (Covered.naturals.atDepth (n i)).any fun j =>
      (paths syntaxCover (G.Allows (p i)) (u i) (stage z j)).test (n i))
  apply (Covered.nums (hn.carry Tm)).any (g := fun z j =>
    (paths syntaxCover (G.Allows (p z.1)) (u z.1) (stage z.2 j)).test (n z.1))
  exact C.path Covered.termsCover (allowed ((hp.carry Tm).carry Nat))
    ((hu.carry Tm).carry Nat) (C.orbit syntaxOps.star ((C.arg a Tm).carry Nat) (C.arg _ Nat))
    ((hn.carry Tm).carry Nat)

theorem testCode (hp : C a p) (hn : C a n) : C a (fun i => (test (p i)).test (n i)) := by
  have h := (C.arg a (Tm × Tm)).fst
  let one (i : δ) (e : Tm × Tm) :=
    (repeatTest e.1).test (n i) || (demandTest (p i) e.1).test (n i)
  have t := hn.carry (Tm × Tm)
  have r := (repeatCode h t).or (demandCode (hp.carry (Tm × Tm)) h t)
  have u := hp.all (g := one) r
  exact u.congr fun i => by unfold test Probe.every StrictSchedule.either; rfl

theorem program :
    ∃ f, EffectiveStrategy f ∧ Legal f ∧ Catches f ∧
      ∀ x y, Converts x y → Intersect f x y ∨ Repeats x := by
  have checked : StrictSchedule.Checks rule := ⟨testCode,repeatCode⟩
  obtain ⟨f,h,l,c,m⟩ := StrictSchedule.runRule rule checked dev Covered.termsCover TreeCode.onto
  refine ⟨f,h,?_,?_,?_⟩
  · intro x
    rcases l x with ⟨e,s⟩|e
    · change steps x = [] at e
      exact .inl ⟨fun y hy => List.not_mem_nil (e ▸ (mem_steps_iff_step _ _).mpr hy),s⟩
    exact .inr (single e)
  · intro x y e
    obtain ⟨n,r⟩ := c x y (toPath e)
    exact ⟨n,ofPath r⟩
  · intro x y e
    obtain ⟨z,u,v⟩ := joined e
    exact m x y ⟨z,toPath u,toPath v⟩

end FrontierResearch.Ray
