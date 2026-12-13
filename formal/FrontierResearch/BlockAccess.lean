import FrontierResearch.BlockRun

/-! Before committing to a cycle, keep a consecutive block of
development iterates available for every nearby target. -/
namespace FrontierResearch.Block
open Beta Strategy Cofinal Protect Tail DirectedReturn Ray

variable {p : Table Tm} {x y t u v : Tm} {k : Nat}

def Strong (p : Table Tm) (x : Tm) :=
  ∀ y ∈ targets x, ∃ n, ∀ i ∈ List.range (n+1), Route p x (stage y (n+i))

def ClearFrom (p : Table Tm) (x : Tm) :=
  ∀ u v, Route p x u → Fixed p u v → Strong p u

def Period (t : Tm) (k : Nat) := stage t (k+1) = t

theorem recurrent (a : Period t k) : Recurrent G t := by
  apply (recurrent_iff G).mpr
  have r := develops (stage t 1) k
  unfold Period at a
  rw [Nat.add_comm,Ray.add] at a
  rw [a] at r
  exact r

theorem cycle (a : Period t k) (i : Nat) : stage t (i+(k+1)) = stage t i := by
  rw [Nat.add_comm,Ray.add,show stage t (k+1) = t from a]

theorem hit (a : Period t k) (i : Nat) :
    ∃ j ∈ List.range (k+1), stage t i = stage t j := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases m : i < k+1
    · exact ⟨i,List.mem_range.mpr m,rfl⟩
    obtain ⟨j,b,e⟩ := ih (i-(k+1)) (by omega)
    exact ⟨j,b,by rw [← e,← cycle a (i-(k+1)), Nat.sub_add_cancel (by omega)]⟩

theorem Strong.demand (h : Strong p x) : Demand p x := by
  intro y m
  obtain ⟨n,w⟩ := h _ m
  exact ⟨_,w 0 (List.mem_range.mpr (Nat.zero_lt_succ _))⟩

theorem step (c : ClearFrom p x) (r : Route p x u) (a : Par u v) :
    ∃ n, ∀ j, n ≤ j → j ≤ n+n → Route p x (stage v j) := by
  suffices ∀ b d, Route p x b → Segment v b d → d = v →
      ∃ n, ∀ j, n ≤ j → j ≤ n+n → Route p x (stage v j) from
    this u v r (serialize a) rfl
  intro b d m path
  induction path with
  | nil => rintro rfl; exact ⟨0,fun j _ h => by rw [show j = 0 by omega]; exact m⟩
  | @cons b d _ e _ ih =>
    intro eq
    by_cases fixed : ∃ w, Fixed p b w
    · obtain ⟨w,h⟩ := fixed
      obtain ⟨n,g⟩ := c _ _ m h v (finite e.2)
      refine ⟨n,fun j l z => ?_⟩
      rw [← Nat.add_sub_of_le l]
      exact m.trans (g _ (List.mem_range.mpr (by omega)))
    exact ih (m.trans (.one ⟨e.1,fun _ h => (fixed ⟨_,h⟩).elim⟩)) eq

theorem phase (c : ClearFrom p x) (a : G.Red x t) :
    ∃ n, Route p x (stage t n) := by
  apply a.snocInd (motive := fun y => ∃ n, Route p x (stage y n)) ⟨0,.nil _⟩
  rintro u v _ ⟨n,m⟩ e
  obtain ⟨i,h⟩ := step c m (tracks (step_imp_par (single e)) n)
  exact ⟨n+i,by rw [Ray.add]; exact h i (Nat.le_refl _) (by omega)⟩

def On (p : Table Tm) (x t : Tm) (n : Nat) := Route p x (stage t n)

theorem periodic (p x) (e : Period t k) : Cyclic (On p x t) (k+1) := by
  intro i
  unfold On
  rw [cycle e]

theorem jump (c : ClearFrom p x) (t) : Jumps (On p x t) := by
  intro i r
  obtain ⟨n,h⟩ := step c r (par_star (par_refl _))
  exact ⟨n,fun j l b => by unfold On; rw [Ray.add t (i+1)]; exact h j l b⟩

theorem unmarked (cx : ClearFrom p x) (cy : ClearFrom p y)
    (xt : G.Red x t) (yt : G.Red y t) (a : Period t k) : Share (G.Allows p) x y := by
  obtain ⟨_,r,s⟩ := meet (periodic p x a) (periodic p y a) (Nat.zero_lt_succ _)
    (phase cx xt) (phase cy yt) (jump cx t) (jump cy t)
  exact ⟨_,r,s⟩

end FrontierResearch.Block
