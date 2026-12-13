import FrontierResearch.BlockCode

/-! One numerical program before quantifying over inputs. Even a
detector with false alarms gives a uniform cofinal strategy. -/
namespace FrontierResearch.Block
open Beta Strategy Cofinal Protect Tail Eff Enumeration Strict
open StrictSchedule (either)
open Ray (stage targets)
variable {b : Warning} (d : Detector b)
  {δ : Type} {a n k : δ → Nat} {u v t z : δ → Tm} {p : δ → Table Tm}

theorem shareCode (hp : C a p) (hu : C a u) (hv : C a v) (hn : C a n) :
    C a (fun i => (shareTest (p i) (u i) (v i)).test (n i)) := by
  apply (Covered.termsCover hn).any (g := fun i w =>
    (paths syntaxCover (Fixed (p i)) (u i) w).test (n i) &&
    (paths syntaxCover (Fixed (p i)) (v i) w).test (n i))
  have z := C.arg a Tm
  exact (C.route Covered.termsCover (hp.carry _) (hu.carry _) z (hn.carry _)).and
    (C.route Covered.termsCover (hp.carry _) (hv.carry _) z (hn.carry _))

theorem compareCode (hp : C a p) (hu : C a u) (hv : C a v) (hn : C a n) :
    C a (fun i => (compareTest d (p i) (u i) (v i)).test (n i)) :=
  (strongCode hp hu hn).or ((strongCode hp hv hn).or
    ((flagCode d hu hv hn).or (shareCode hp hu hv hn)))

theorem keyCode (hp : C a p) (hu : C a u) (hn : C a n) :
    C a (fun i => (keyTest d (p i) (u i)).test (n i)) := by
  have e := (strongCode hp hu hn).or ((flagCode d hu hu hn).or (campCode hp hu hn))
  have j := hp.all (g := fun i v => (compareTest d (p i) (u i) v.1).test (n i))
    (compareCode d (hp.carry _) (hu.carry _) (C.arg a (Tm × Tm)).fst (hn.carry _))
  exact e.and j

theorem testCode (hp : C a p) (hn : C a n) :
    C a (fun i => (test d (p i)).test (n i)) := by
  apply hp.all (g := fun i u => (keyTest d (p i) u.1).test (n i))
  exact keyCode d (hp.carry _) (C.arg a (Tm × Tm)).fst (hn.carry _)

include d in
theorem program (c : Covers b) :
    ∃ f, EffectiveStrategy f ∧ Legal f ∧ Catches f ∧
      ∀ x y, Converts x y → Intersect f x y ∨ Flag b x x := by
  have check : StrictSchedule.Checks (rule d c) :=
    ⟨testCode d,fun h m => flagCode d h h m⟩
  obtain ⟨f,h,l,s,r⟩ := StrictSchedule.runRule (rule d c) check dev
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
  · intro x y e
    obtain ⟨w,j,k⟩ := joined e
    exact r x y ⟨w,toPath j,toPath k⟩

include d in
theorem uniform (c : Covers b) :
    ∃ f, EffectiveStrategy f ∧ Legal f ∧ (∀ t, Proper.Acts f t) ∧ Catches f ∧
      ∀ x y, Converts x y → Intersect f x y ∨ (Flag b x x ∧ ¬ Clock.Tagged x) := by
  obtain ⟨g,h,l,s,m⟩ := program d c
  obtain ⟨k,e,j,r,w,v⟩ := Clock.improve g h l s
  refine ⟨Proper.repair k,Proper.effective e,fun x => Proper.legalAt (Proper.moves j x),
    Proper.moves j,?_,?_⟩
  · intro x y a
    obtain ⟨i,p⟩ := r x y a
    obtain ⟨o,q⟩ := Proper.kept k x i
    exact ⟨o,by rw [q]; exact p⟩
  intro x y xy
  by_cases o : Clock.Tagged x
  · exact .inl (Proper.meetings (w _ _ o xy))
  exact (m _ _ xy).imp (fun z => Proper.meetings (Clock.retain v xy o z)) fun t => ⟨t,o⟩

include d in
theorem sufficient (c : Covers b)
    (exactOn : ∀ u v, Periodic u → Periodic v → b u v → ¬ Same G u v) : ProtectBeta.Goal := by
  obtain ⟨f,h,l,_,m⟩ := program d c
  refine ⟨f,h,l,fun x y xy => (m x y xy).resolve_right ?_⟩
  rintro ⟨u,v,a,j,r,s,i⟩
  exact exactOn u v r s i (G.join a j)

end FrontierResearch.Block
