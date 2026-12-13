import FrontierResearch.Controls
import FrontierResearch.Seed

/-! Contractions only. This is a stricter variant of the second statement.
A cofinal unary map may fail the orbit-intersection requirement even on
two closed terms in a finite strongly connected reduction graph. -/
namespace FrontierResearch.Strict
open Beta Tm Cofinal Enumeration Diagonal Eff
open RedirectCore (iterate_add)

def Legal (f : Tm → Tm) := ∀ x, ((∀ y, ¬ Step x y) ∧ f x = x) ∨ Step x (f x)
def Catches (f : Tm → Tm) := ∀ x y, Multi x y → ∃ n, Multi y (System.iterate f x n)
def Intersect (f : Tm → Tm) (x y : Tm) :=
  ∃ m n, System.iterate f x m = System.iterate f y n

theorem orbitRed {f : Tm → Tm} (leg : Legal f) (x : Tm) (n : Nat) :
    Multi x (System.iterate f x n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [System.iterate]
    rcases leg (System.iterate f x n) with ⟨_,h⟩|e
    · rw [h]; exact ih
    · exact .tail ih e

/-- Orbit intersection for a contraction strategy implies cofinality. -/
theorem necessary {f : Tm → Tm} (leg : Legal f)
    (meet : ∀ x y, Converts x y → Intersect f x y) : Catches f := by
  intro x y h
  obtain ⟨m,n,e⟩ := meet x y (converted h)
  exact ⟨m,by rw [e]; exact orbitRed leg _ _⟩

/-- V V V returns to itself by two head contractions. Full reduction
under lambda adds two more vertices. The independent omega redex lets
a deterministic strategy stay at any one of them. -/
def V := lam (lam (app (app (var 1) (var 0)) (var 1)))
def tag (t : Tm) := lam (app (app (var 0) Controls.omega) t)
def X := tag (app (app V V) V)
def Y := tag (app (lam (app (app V (var 0)) V)) V)
def Z := tag (app (lam (app (lam (app (app (var 1) (var 0)) (var 1))) V)) V)
def W := tag (app (lam (app (app (var 0) V) (var 0))) V)

theorem four :
    steps X = [X,Y] ∧ steps Y = [Y,X,Z] ∧ steps Z = [Z,Y,W] ∧ steps W = [W,X] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem closed : Closed X ∧ Closed Y := by
  letI := ClosedVariants.Restricted.closedDec 0 X
  letI := ClosedVariants.Restricted.closedDec 0 Y
  decide

def cone := [X,Y,Z,W]

theorem stable {t u : Tm} (m : t ∈ cone) (e : Step t u) : u ∈ cone := by
  have h := (mem_steps_iff_step _ _).mpr e
  simp only [cone,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;>
    simp only [cone,four.1,four.2.1,four.2.2.1,four.2.2.2,List.mem_cons,
      List.not_mem_nil,or_false] at h ⊢ <;> grind

theorem returns {t : Tm} (m : t ∈ cone) : Multi t X := by
  have yx : Step Y X := (mem_steps_iff_step _ _).mp (by rw [four.2.1]; exact .tail _ (.head _))
  simp only [cone,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact .refl _
  · exact .tail (.refl _) yx
  · have zy : Step Z Y :=
      (mem_steps_iff_step _ _).mp (by rw [four.2.2.1]; exact .tail _ (.head _))
    exact .tail (.tail (.refl _) zy) yx
  · exact .tail (.refl _) ((mem_steps_iff_step _ _).mp
      (by rw [four.2.2.2]; exact .tail _ (.head _)))

def bad (t : Tm) := if t ∈ cone then t else Strategy.A t

theorem computable : EffectiveStrategy bad := by
  apply effective_iff.mpr
  have i := C.id Tm
  exact ((i.memL (C.const _ cone)).cond i (effective_iff.mp effectiveStrategies.1)).congr
    fun t => by simp [bad]

theorem legal : Legal bad := by
  intro t
  unfold bad
  split
  · rename_i m
    right
    apply (mem_steps_iff_step _ _).mp
    simp only [cone,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;>
      simp only [four.1,four.2.1,four.2.2.1,four.2.2.2,List.mem_cons_self]
  · exact Strategy.oneStep t


theorem toCone {x y : Tm} (c : x ∈ cone) (h : Multi x y) : y ∈ cone := by
  induction h with
  | refl => exact c
  | tail _ e ih => exact stable ih e

theorem xy : Step X Y := (mem_steps_iff_step _ _).mp (by rw [four.1]; exact .tail _ (.head _))

theorem fromX {t : Tm} (m : t ∈ cone) : Multi X t := by
  have a := Multi.tail (.refl _) xy
  have b : Multi X Z := .tail a ((mem_steps_iff_step _ _).mp
    (by rw [four.2.1]; exact .tail _ (.tail _ (.head _))))
  simp only [cone,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact .refl _
  · exact a
  · exact b
  · exact .tail b ((mem_steps_iff_step _ _).mp
      (by rw [four.2.2.1]; exact .tail _ (.tail _ (.head _))))

theorem track (x : Tm) (n : Nat) :
    System.iterate bad x n = System.iterate Strategy.A x n ∨
      System.iterate bad x n ∈ cone := by
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    rw [System.iterate,System.iterate]
    by_cases m : System.iterate bad x n ∈ cone
    · right
      change bad _ ∈ cone
      exact (show bad (System.iterate bad x n) = System.iterate bad x n from if_pos m).symm ▸ m
    · left
      exact (show bad (System.iterate bad x n) = Strategy.A (System.iterate bad x n)
        from if_neg m).trans (congrArg Strategy.A (ih.resolve_right m))

theorem catches : Catches bad := by
  intro x y h
  obtain ⟨n,r⟩ := Strategy.cofinal h
  refine ⟨n,?_⟩
  rcases track x n with e|c
  · exact e.symm ▸ r
  · obtain ⟨z,yz,tz⟩ := joined ((graph.reverse (converted h)).trans
      (converted (orbitRed legal x n)))
    exact Strategy.trans yz (Strategy.trans (returns (toCone c tz)) (fromX c))

theorem stays {x : Tm} (h : x ∈ cone) (n : Nat) : System.iterate bad x n = x := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [System.iterate,ih]; exact if_pos h

theorem separation :
    EffectiveStrategy bad ∧ Legal bad ∧ Catches bad ∧
    Closed X ∧ Closed Y ∧ Step X Y ∧ ¬ Intersect bad X Y := by
  refine ⟨computable,legal,catches,closed.1,closed.2,xy,?_⟩
  rintro ⟨m,n,h⟩
  rw [stays (x := X) (by simp [cone]),stays (x := Y) (by simp [cone])] at h
  exact (by decide : X ≠ Y) h

end FrontierResearch.Strict
