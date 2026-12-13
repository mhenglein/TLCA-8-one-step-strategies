import FrontierResearch.StrictProgram

/-! Recurrent vertices admit positive certificates. A single strategy on
the whole system can therefore cover all classes without a nontrivial
terminal component. No test of non-recurrence is involved. -/
namespace FrontierResearch.DirectedReturn
open Cofinal Eff StrictSchedule Escape
variable {α : Type} (g : System α)

def Recurrent (x : α) := ∀ y, g.Red x y → g.Red y x

theorem recurrent_iff {x} : Recurrent g x ↔ g.Red (g.dev x) x := by
  refine ⟨fun h => h _ (g.develops x),?_⟩
  intro back y xy
  apply xy.snocInd (motive := fun v => g.Red v x) (.nil x)
  intro u v _ ux e
  exact (g.project u v x (.inl e) ux).trans back

theorem hereditary {x y} (h : Recurrent g x) (r : g.Red x y) : Recurrent g y :=
  fun _ a => (h _ (r.trans a)).trans r

/-- Two distinct vertices in one reachable recurrent component. -/
def Obstruction (x : α) :=
  ∃ t, g.Red x t ∧ g.Red (g.dev t) t ∧ ∃ v, g.Edge t v ∧ v ≠ t

theorem simple_iff {x} : Simple g x ↔ ¬ Obstruction g x := by
  constructor
  · rintro h ⟨t,xt,d,v,tv,ne⟩
    have r := (recurrent_iff g).mpr d
    rcases h with a|⟨s,xs,only⟩
    · obtain ⟨u,tu,out⟩ := a t xt
      exact out (r _ tu)
    · obtain ⟨w,tw,sw⟩ := g.join xt xs
      have st : g.Red s t := sw.trans (r w tw)
      exact ne ((only v (st.trans (.one tv))).trans (only t st).symm)
  · intro h
    by_cases a : Escapes g x
    · exact .inl a
    right
    apply Classical.byContradiction
    intro no
    apply a
    intro t xt
    apply Classical.byContradiction
    intro k
    have r : Recurrent g t := fun u tu =>
      Classical.byContradiction fun bad => k ⟨u,tu,bad⟩
    refine no ⟨t,xt,fun u tu => ?_⟩
    apply tu.snocInd (motive := fun v => v = t) rfl
    rintro _ v _ rfl e
    exact Classical.byContradiction fun ne =>
      h ⟨_,xt,(recurrent_iff g).mp r,v,e,ne⟩

variable [DecidableEq α] (a : Cover α)
def witness (x : α) : Probe (Obstruction g x) :=
  Probe.someOf (p := fun t => g.Red x t ∧ g.Red (g.dev t) t ∧
      ∃ v, g.Edge t v ∧ v ≠ t) a fun t =>
    (paths a g.Edge x t).both ((paths a g.Edge (g.dev t) t).both
      (Probe.someOf (p := fun v => g.Edge t v ∧ v ≠ t) a fun v =>
        (Probe.check (g.Edge t v)).both (Probe.check (v ≠ t))))

def plan : Rule g :=
  plain (Obstruction g) (witness g a) fun {_ x _} hp hs h => by
    by_cases b : Obstruction g x
    · exact .inr b
    exact .inl (merge g hp hs ((simple_iff g).mpr b) h)

variable [Numbered α]
theorem checks (d : Development g) (cov : Covered a) : Checks (plan g a) := by
  refine ⟨fun _ _ => C.const _ true,?_⟩
  intro δ b n x hx hn
  have t := C.arg b α
  have u := C.arg (extra b α) α
  have e := d.edge (t.carry _) u
  have ne : C (extra (extra b α) α)
      (fun z => decide (z.2 ≠ z.1.2)) := by
    refine (u.eq (t.carry _)).not.congr ?_
    intro i
    simp
  have k := (cov (hn.carry α)).any
    (g := fun i v => decide (g.Edge i.2 v) && decide (v ≠ i.2)) (e.and ne)
  have edges : Rel (extra b α) (fun _ => g.Edge) := by
    intro σ c j v w _
    exact d.edge
  exact (cov hn).any (g := fun i v => (paths a g.Edge (x i) v).test (n i) &&
    ((paths a g.Edge (g.dev v) v).test (n i) &&
      (a.atDepth (n i)).any fun u => decide (g.Edge v u) && decide (u ≠ v)))
    ((C.path cov edges (hx.carry _) t (hn.carry _)).and
      ((C.path cov edges (d.dev.eval t) t (hn.carry _)).and k))

theorem uniform (d : Development g) (cov : Covered a)
    (onto : ∀ n, ∃ x : α, code x = n) :
    ∃ f, Rewriting.Total f ∧ Outcome g (Obstruction g) f :=
  runRule (plan g a) (checks g a d cov) d cov onto

end FrontierResearch.DirectedReturn
