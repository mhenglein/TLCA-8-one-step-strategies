import FrontierResearch.TailExtend
import FrontierResearch.MeetingTime

/-! The extra test uses only finitely many iterates and allowed paths
at each depth. No input to the program asserts recurrence or conversion. -/
namespace FrontierResearch.Tail
open Beta Strategy Enumeration Cofinal Eff Strict DirectedBeta ProtectBeta
variable (h : Guide)

def point (p : Table Tm) (u : Tm) (k : Nat) : Probe (Checkpoint h p u k) :=
  (Probe.every (p := fun i => Route p (atN h u i) (atN h u k)) (List.range k) fun i =>
    paths syntaxCover (G.Allows p) (atN h u i) (atN h u k)).iff
      (by simp only [List.mem_range,Checkpoint])

def test (p : Table Tm) : Probe (Good h p) :=
  Probe.every (p := fun (e : Tm × Tm) => ∃ k, Checkpoint h p e.1 (k+1)) p fun e =>
    Probe.someOf (p := fun k => Checkpoint h p e.1 (k+1)) Covered.naturals fun k =>
      point h p e.1 (k+1)

def rule (agree : Agrees h) : StrictSchedule.Rule G where
  good := Good h
  skip _ := False
  check := test h
  except _ := Probe.check False
  start := by simp [Good]
  extend := by
    intro p x y v s g e
    obtain ⟨k,b,r,m⟩ := extend h agree v s g e
    exact ⟨k,b,r,.inl m⟩

theorem dev : Development G := ⟨syntaxOps.steps,syntaxOps.star⟩
variable {δ : Type} {b n k : δ → Nat} {u : δ → Tm} {p : δ → Table Tm}

theorem allowed (hp : C b p) : Rel b (fun i => G.Allows (p i)) := by
  intro σ a j x y m
  exact dev.allows (hp.onArgs (r := j) m)

theorem pointCode (eff : C code h.f) (hp : C b p) (hu : C b u) (hk : C b k)
    (hn : C b n) : C b (fun i => (point h (p i) (u i) (k i)).test (n i)) := by
  apply hk.range.all (g := fun i j =>
    (paths syntaxCover (G.Allows (p i)) (atN h (u i) j) (atN h (u i) (k i))).test (n i))
  exact C.path Covered.termsCover (allowed (hp.carry Nat))
    (C.orbit eff (hu.carry _) (C.arg _ Nat)) ((C.orbit eff hu hk).carry _) (hn.carry _)

theorem testCode (eff : C code h.f) (hp : C b p) (hn : C b n) :
    C b (fun i => (test h (p i)).test (n i)) := by
  apply hp.all (g := fun i e => (Covered.naturals.atDepth (n i)).any
    (fun j => (point h (p i) e.1 (j+1)).test (n i)))
  apply (Covered.nums (hn.carry (Tm × Tm))).any (g := fun z j =>
    (point h (p z.1) z.2.1 (j+1)).test (n z.1))
  exact pointCode h eff ((hp.carry _).carry _) ((C.arg b (Tm × Tm)).fst.carry _)
    (C.arg _ Nat).succ ((hn.carry _).carry _)

theorem upgrade (agree : Agrees h) (eff : EffectiveStrategy h.f) : Goal := by
  have checks : StrictSchedule.Checks (rule h agree) :=
    ⟨testCode h (effective_iff.mp eff),fun _ _ => C.const _ false⟩
  obtain ⟨f,c,l,_,m⟩ := StrictSchedule.runRule (rule h agree) checks dev
    Covered.termsCover TreeCode.onto
  refine ⟨f,c,?_,?_⟩
  · intro x
    rcases l x with ⟨e,s⟩|e
    · change steps x = [] at e
      exact .inl ⟨fun y hy => List.not_mem_nil (e ▸ (mem_steps_iff_step x y).mpr hy),s⟩
    exact .inr ((mem_steps_iff_step _ _).mp e)
  intro x y e
  obtain ⟨z,u,v⟩ := joined e
  exact (m x y ⟨z,toPath u,toPath v⟩).resolve_right id

/-- Q005 is equivalent to a cofinal strategy that only needs to
synchronize pairs of recurrent forks. The strategy may change. -/
theorem equivalence : Goal ↔ Core := by
  constructor
  · rintro ⟨f,c,l,m⟩
    exact ⟨f,c,l,necessary l m,fun x y xy _ _ _ _ => m x y xy⟩
  rintro ⟨f,c,l,t,m⟩
  refine upgrade ⟨f,l,t⟩ ?_ c
  rintro x y ⟨z,a,b⟩ rx ry fx fy
  exact m x y ((converted (ofPath a)).trans (graph.reverse (converted (ofPath b))))
    ((recurrent _).mpr rx) ((recurrent _).mpr ry) (branch fx) (branch fy)

end FrontierResearch.Tail
