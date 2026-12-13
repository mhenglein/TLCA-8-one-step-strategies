import FrontierResearch.PhaseWave

/-! A path through m development cycles needs at most m-1 parallel
edges to enter the target cycle. Shift the suffix when jumping to
the last edge out of a cycle, so that the endpoints still match. -/
namespace FrontierResearch.Phase
open Beta Strategy Cofinal Protect Tail Block
open Ray (Repeats stage develops)
variable {u v x y z : Tm} {k n : Nat}

def Edge (l : List Tm) (y x z : Tm) :=
  Adj x z ∧ (Around x y ∨ ∃ c ∈ l, Around x c)

theorem cut {l : List Tm} {c : Tm} (p : Path (Edge l y) x z) :
    Path (Edge (l.erase c) y) x z ∨
      ∃ a b, Adj a b ∧ Around a c ∧ Path (Edge (l.erase c) y) b z := by
  induction p with
  | nil => exact .inl (.nil _)
  | @cons a b _ e _ ih =>
    rcases ih with h|h
    · by_cases g : Around a c
      · exact .inr ⟨a,b,e.1,g,h⟩
      refine .inl (.cons ⟨e.1,e.2.imp_right ?_⟩ h)
      rintro ⟨d,m,r⟩
      have ne : d ≠ c := by rintro rfl; exact g r
      exact ⟨d,(List.mem_erase_of_ne ne).mpr m,r⟩
    exact .inr h

theorem jump {l : List Tm} (p : Path (Edge l y) x y) (i : Nat) :
    ∃ j, Short l.length (stage x i) (stage y j) := by
  generalize h : l.length = n
  induction n using Nat.strongRecOn generalizing l x i with
  | ind n ih =>
    subst n
    cases p with
    | nil => exact ⟨i,.nil _ _⟩
    | @cons _ t _ e tail =>
      rcases e.2 with r|⟨c,m,r⟩
      · obtain ⟨s,a⟩ := (r.rev e.1.1).move i
        exact ⟨s,by rw [a]; exact .nil _ _⟩
      have last : ∃ a b, Adj a b ∧ Around a c ∧ Path (Edge (l.erase c) y) b y := by
        rcases cut (c := c) tail with g|g
        · exact ⟨_,t,e.1,r,g⟩
        exact g
      obtain ⟨a,b,ab,ac,p⟩ := last
      obtain ⟨s,q⟩ := (ac.trans (r.rev e.1.1)).move i
      have len : (l.erase c).length + 1 = l.length := by
        have := List.length_pos_of_mem m
        rw [List.length_erase_of_mem m]; omega
      obtain ⟨j,h⟩ := ih _ (by exact Nat.lt_of_succ_le (Nat.le_of_eq len)) p s rfl
      exact ⟨j,by rw [← q,← len]; exact .cons (ab.track s) h⟩

def CycleBound (n : Nat) (x : Tm) := ∃ l : List Tm, l.length ≤ n+1 ∧
  ∀ u, Same G x u → Periodic u → ∃ c ∈ l, Around u c

theorem annotate {l : List Tm} {c : Tm} (p : Path Adj u v)
    (h : ∀ t, Same G x t → Periodic t → ∃ a ∈ l, Around t a)
    (s : Same G x u) (r : Around v c) (b : Periodic v) :
    Path (Edge (l.erase c) v) u v := by
  induction p with
  | nil => exact .nil _
  | @cons a d _ e _ ih =>
    have f := down G (toPath (par_imp_multi e.2.2))
    refine .cons ⟨e,?_⟩ (ih (tr G s f) r b)
    obtain ⟨t,m,g⟩ := h a s e.1
    by_cases q : t = c
    · subst t; exact .inl (g.trans (r.rev b))
    exact .inr ⟨_,(List.mem_erase_of_ne q).mpr m,g⟩

theorem distance (c : CycleBound n x) (s : Same G x u) (t : Same G x v)
    (a : Periodic u) (b : Periodic v) : ∃ j, Short n u (stage v j) := by
  obtain ⟨l,len,h⟩ := c
  obtain ⟨d,m,r⟩ := h v t b
  have p := exactPath a b (tr G (sym G s) t)
  obtain ⟨j,z⟩ := jump (annotate p h s r b) 0
  refine ⟨j,z.weaken ?_⟩
  rw [List.length_erase_of_mem m]
  omega

end FrontierResearch.Phase
