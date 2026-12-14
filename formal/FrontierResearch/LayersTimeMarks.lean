import FrontierResearch.LayersRounds

/-! A positive budget bounds a label's time by the number of rounds
of its own colour. At an immediate redex this bound is attained. -/
namespace FrontierResearch.Layers.Time

abbrev Counts := Bool → Nat
def counts (i j : Nat) : Counts := fun c => if c then i else j
def tick (k : Counts) (c : Bool) : Counts := fun d => if d = c then k d + 1 else k d

def Limit (k : Counts) (q : Mark) :=
  ∀ d, 0 < q.budget d → q.time ≤ k d
def Ready (k : Counts) (q : Mark) :=
  ∀ d, 0 < q.budget d → q.budget (!d) = 0 ∧ q.time = k d

structure Good (k : Counts) (t : Timed) : Prop where
  labels : t.labels (Limit k)
  redexes : t.every (Ready k)

/-- A term may also be inserted in function position. -/
def Insert (k : Counts) (t : Timed) := Good k t ∧ t.redex (Ready k)

variable {k : Counts} {c : Bool} {p q : Mark} {t b f a : Timed} {n m : Nat}

theorem budgetMix (p q : Mark) (d : Bool) :
    (p.mix q).budget d = min (p.budget d) (q.budget d) := by
  cases d <;> rfl

theorem budgetNext (p : Mark) (d : Bool) :
    p.next.budget d = p.budget d - 1 := by
  cases d <;> rfl

theorem Ready.le (r : Ready k q) : Limit k q :=
  fun d h => Nat.le_of_eq (r d h).2

theorem Limit.step (h : Limit k q) (c : Bool) : Limit (tick k c) q := by
  intro d pos
  have := h d pos
  unfold tick
  split <;> omega

theorem Limit.mix (h : Limit k p) (g : Limit k q) : Limit k (p.mix q) := by
  intro d pos
  rw [budgetMix] at pos
  have u := h d (by omega)
  have v := g d (by omega)
  change max p.time q.time ≤ k d
  omega

theorem Ready.mix (h : Ready k p) (g : Limit k q) : Ready k (p.mix q) := by
  intro d pos
  rw [budgetMix] at pos
  obtain ⟨z,e⟩ := h d (by omega)
  have := g d (by omega)
  rw [budgetMix]
  change _ ∧ max p.time q.time = k d
  omega

theorem Limit.mixReady (h : Limit k p) (g : Ready k q) : Ready k (p.mix q) := by
  have e : p.mix q = q.mix p := by
    simp only [Mark.mix, Nat.min_comm, Nat.max_comm]
  exact e.symm ▸ g.mix h

theorem Ready.stay (h : Ready k q) (off : ¬ 0 < q.budget c) : Ready (tick k c) q := by
  intro d pos
  have ne : d ≠ c := fun e => off (e ▸ pos)
  rw [tick,if_neg ne]
  exact h d pos

/-- A successor can still carry a positive budget only for the
contracting colour. Its time is precisely the new count. -/
theorem Ready.advance (h : Ready k q) (on : 0 < q.budget c) :
    Ready (tick k c) q.next := by
  intro d pos
  obtain ⟨z,e⟩ := h c on
  rw [budgetNext] at pos ⊢
  have eq : d = c := by
    cases d <;> cases c <;> simp only [Bool.not_false,Bool.not_true] at z <;> first | rfl | omega
  subst d
  rw [tick,if_pos rfl,z]
  exact ⟨rfl,congrArg Nat.succ e⟩

theorem Ready.allowed (h : Ready k q) (on : 0 < q.budget c) (room : k c < counts n m c) :
    q.allowed n m := by
  obtain ⟨z,e⟩ := h c on
  cases c with
  | false => exact .inr ⟨⟨on,z⟩,e.symm ▸ room⟩
  | true => exact .inl ⟨⟨on,z⟩,e.symm ▸ room⟩

theorem goodVar {i : Nat} (p : Limit k q) : Good k (.var q i) := ⟨p,True.intro⟩

theorem goodLam (p : Limit k q) (g : Good k b) : Good k (.lam q b) :=
  ⟨⟨p,g.labels⟩,g.redexes⟩

theorem goodApp (p : Limit k q) (r : f.redex (Ready k)) (u : Good k f) (v : Good k a) :
    Good k (.app q f a) :=
  ⟨⟨p,u.labels,v.labels⟩,r,u.redexes,v.redexes⟩

theorem Good.body (g : Good k (.lam q b)) : Good k b :=
  ⟨g.labels.2,g.redexes⟩

theorem Good.fn (g : Good k (.app q f a)) : Good k f :=
  ⟨g.labels.2.1,g.redexes.2.1⟩

theorem Good.arg (g : Good k (.app q f a)) : Good k a :=
  ⟨g.labels.2.2,g.redexes.2.2⟩

theorem Good.root (g : Good k t) : Limit k t.root := by
  cases t with
  | var => exact g.labels
  | lam => exact g.labels.1
  | app => exact g.labels.1

theorem Good.bump (g : Good k t) (p : Limit k q) : Good k (t.bump Mark.mix q) := by
  cases t with
  | var => exact goodVar (p.mix g.root)
  | lam => exact goodLam (p.mix g.root) g.body
  | app => exact goodApp (p.mix g.root) g.redexes.1 g.fn g.arg

theorem Good.insert (g : Good k t) (p : Ready k q) : Insert k (t.bump Mark.mix q) := by
  refine ⟨g.bump p.le,?_⟩
  cases t with
  | lam => exact p.mix g.root
  | _ => exact True.intro

theorem Insert.bump (g : Insert k t) (p : Limit k q) : Insert k (t.bump Mark.mix q) := by
  refine ⟨g.1.bump p,?_⟩
  cases t with
  | lam => exact p.mixReady g.2
  | _ => exact True.intro

end FrontierResearch.Layers.Time
