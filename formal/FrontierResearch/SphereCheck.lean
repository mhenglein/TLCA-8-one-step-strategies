import FrontierResearch.SphereCriterion

/-! A bounded search. Fuel limits the extra radius and the ordinary paths,
not the number of terms in a ball. A failed stage is inconclusive. -/
namespace FrontierResearch.Sphere
open Beta Cofinal Strategy Protect Block Ends
open Tail (G)
open Ray (stage)
open Boundary (image inImage)
variable {x y t u v s : Tm} {n m k : Nat}

def options (l : List Tm) (u : Tm) := if decide (u ∈ l) then [] else G.next u

def routes (l : List Tm) (s : Tm) : Nat → List Tm
  | 0 => [s]
  | d+1 => routes l s d ++ (routes l s d).flatMap (options l)

variable {d : Nat} {l b : List Tm}

theorem optionStep : v ∈ options l u ↔ G.Edge u v ∧ u ∉ l := by
  by_cases i : u ∈ l <;> simp [options,i,System.Edge]

theorem longer (h : n ≤ m) : routes l s n ⊆ routes l s m := by
  induction h with
  | refl => exact List.Subset.refl _
  | step _ ih => exact fun _ i => List.mem_append.mpr (.inl (ih i))

theorem routeSound (i : t ∈ routes l s d) : Avoid l s t := by
  induction d generalizing t with
  | zero => cases List.mem_singleton.mp i; exact .nil _
  | succ d ih =>
    rcases List.mem_append.mp i with a|a
    · exact ih a
    obtain ⟨u,j,e⟩ := List.mem_flatMap.mp a
    exact (ih j).trans (.one (optionStep.mp e))

theorem routeFull (e : Avoid l s t) : ∃ d, t ∈ routes l s d := by
  suffices ∀ u, Avoid l u t → ∀ n, u ∈ routes l s n → ∃ d, t ∈ routes l s d from
    this s e 0 (.head _)
  clear e
  intro u p
  induction p with
  | nil => exact fun n i => ⟨n,i⟩
  | cons h _ ih =>
    exact fun n i => ih (n+1) (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨_,i,optionStep.mpr h⟩)))

theorem allRoutes (h : ∀ t ∈ b, Avoid l s t) : ∃ d, b ⊆ routes l s d := by
  induction b with
  | nil => exact ⟨0,List.nil_subset _⟩
  | cons t b ih =>
    obtain ⟨i,m⟩ := routeFull (h t (.head _))
    obtain ⟨j,e⟩ := ih (fun u a => h u (.tail _ a))
    refine ⟨max i j,fun u z => ?_⟩
    rcases List.mem_cons.mp z with rfl|f
    · exact longer (Nat.le_max_left _ _) m
    · exact longer (Nat.le_max_right _ _) (e f)

def trial (x : Tm) (k n m d : Nat) :=
  let b := layer x k m
  decide (b = []) || (layer x k n).any fun s => decide (b ⊆ routes (region x n) s d)

def check (x : Tm) (k n d : Nat) :=
  decide (stage x (k+1) = x) &&
  (List.range (d+1)).any fun j => trial x k n (n+j+1) d

theorem sound (e : check x k n d = true) : Period x k ∧ Request x k n := by
  obtain ⟨p,a⟩ := Bool.and_eq_true_iff.mp e
  obtain ⟨j,_,b⟩ := List.any_eq_true.mp a
  refine ⟨show stage x (k+1) = x from of_decide_eq_true p,n+j+1,by omega,?_⟩
  rcases Bool.or_eq_true_iff.mp b with f|f
  · exact .inl (of_decide_eq_true f)
  obtain ⟨s,i,h⟩ := List.any_eq_true.mp f
  exact .inr ⟨s,i,fun _ z => routeSound ((of_decide_eq_true h) z)⟩

theorem full (p : Period x k) (r : Request x k n) :
    ∃ a, ∀ d, a ≤ d → check x k n d = true := by
  obtain ⟨m,h,e⟩ := r
  let j := m - (n+1)
  have a : ∃ f, ∀ d, f ≤ d → trial x k n m d = true := by
    rcases e with b|⟨s,i,c⟩
    · exact ⟨0,fun _ _ => Bool.or_eq_true_iff.mpr (.inl (decide_eq_true b))⟩
    obtain ⟨f,g⟩ := allRoutes c
    exact ⟨f,fun _ z => Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
      ⟨s,i,decide_eq_true (fun _ q => longer z (g q))⟩))⟩
  obtain ⟨f,b⟩ := a
  refine ⟨max f j,fun d z => Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true p,List.any_eq_true.mpr ⟨j,List.mem_range.mpr (by omega),?_⟩⟩⟩
  rw [show n+j+1 = m by unfold j; omega]
  exact b d (by omega)

def Accepts := ∀ x k n, Period x k → ∃ d, check x k n d = true

theorem exactCheck : EscapeCondition ↔ Accepts := by
  rw [criterion]
  constructor
  · intro h x k n p
    obtain ⟨a,f⟩ := full p (h x k p n)
    exact ⟨a,f a (Nat.le_refl _)⟩
  · intro h x k p n
    obtain ⟨_,e⟩ := h x k n p
    exact (sound e).2

theorem strategy (h : Accepts) : ProtectBeta.Goal := Ends.sufficient (exactCheck.mpr h)

end FrontierResearch.Sphere
