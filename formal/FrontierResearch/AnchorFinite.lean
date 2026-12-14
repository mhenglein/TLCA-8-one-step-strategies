import FrontierResearch.AnchorProgram

/-! Finite exceptions can be added by choosing finitely many constants.
The proof makes no uniform choice as a function of the input list. -/
namespace FrontierResearch.Anchors
open Beta Strategy Cofinal Protect Tail Block DirectedReturn
open Ray (stage targets Repeats develops)

variable {p q : Table Tm} {x y z u v w t : Tm} {A : Tm → Prop}

open Eff

def add (A : Tm → Prop) (u : Tm) (v : Tm) := v = u ∨ A v

def insert (d : Recognizer A) (u : Tm) : Recognizer (add A u) where
  check v := StrictSchedule.either (Probe.check (v = u)) (d.check v)
  code h n := (h.eq (C.const _ u)).or (d.code h n)

def empty : Recognizer (fun _ => False) where
  check _ := Probe.check False
  code _ _ := C.const _ false

theorem preserve (c : Unique A) (e : Same G x t) (b : ¬ Listed A x) : Unique (add A t) := by
  intro u v d f i j s
  rcases i with rfl|i <;> rcases j with rfl|j
  · rfl
  · exact (b ⟨_,tr G e s,f,j⟩).elim
  · exact (b ⟨_,tr G e (sym G s),d,i⟩).elim
  exact c u v d f i j s

theorem retain (a : Listed A x) (t : Tm) : Listed (add A t) x :=
  let ⟨_,i,d,m⟩ := a; ⟨_,i,d,.inr m⟩

theorem finiteExceptions (d : Recognizer A) (c : Unique A) (l : List Tm)
    (b : ∀ x, Ends.Infinite x → ¬ Ends.EscapeAt x →
      Listed A x ∨ ∃ u ∈ l, Same G x u) : ProtectBeta.Goal := by
  induction l generalizing A with
  | nil =>
    apply sufficient d c
    exact fun x i k => (b x i k).resolve_right (by simp)
  | cons u l ih =>
    by_cases q : ∃ x, Ends.Infinite x ∧ ¬ Ends.EscapeAt x ∧ ¬ Listed A x ∧ Same G x u
    · obtain ⟨x,f,_,a,e⟩ := q
      obtain ⟨t,r,j,_⟩ := f []
      apply ih (insert d t) (preserve c r a)
      intro y h k
      rcases b y h k with m|⟨v,i,g⟩
      · exact .inl (retain m t)
      rcases List.mem_cons.mp i with rfl|i
      · exact .inl ⟨t,tr G g (tr G (sym G e) r),j,.inl rfl⟩
      exact .inr ⟨v,i,g⟩
    apply ih d c
    intro x h k
    apply Classical.or_iff_not_imp_left.mpr
    intro m
    obtain ⟨v,i,g⟩ := (b x h k).resolve_left m
    exact ⟨v,(List.mem_cons.mp i).resolve_left (fun eq =>
      q ⟨x,h,k,m,eq ▸ g⟩),g⟩

theorem finiteOnly (l : List Tm)
    (b : ∀ x, Ends.Infinite x → ¬ Ends.EscapeAt x → ∃ u ∈ l, Same G x u) :
    ProtectBeta.Goal :=
  finiteExceptions empty (fun _ _ _ _ h => h.elim) l (fun x i f => .inr (b x i f))

theorem obstruction (no : ¬ ProtectBeta.Goal) (d : Recognizer A) (c : Unique A)
    (l : List Tm) : ∃ x, Ends.Infinite x ∧ ¬ Ends.EscapeAt x ∧ ¬ Listed A x ∧
      ∀ u ∈ l, ¬ Same G x u := by
  apply Classical.byContradiction
  intro absent
  apply no
  apply finiteExceptions d c l
  intro x i f
  apply Classical.or_iff_not_imp_left.mpr
  intro k
  exact Classical.byContradiction fun n => absent ⟨x,i,f,k,fun u m s => n ⟨u,m,s⟩⟩

end FrontierResearch.Anchors
