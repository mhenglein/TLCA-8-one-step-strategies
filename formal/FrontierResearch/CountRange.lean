import FrontierResearch.PhaseWave
import FrontierResearch.CountAvoid

/-! For a finite list of targets there are only finitely many periodic
starts within any given number of ordinary steps, even though ordinary
backward branching is infinite. -/
namespace FrontierResearch.Count
open Beta Tm Cofinal Strategy
variable {x y z u v w a b t : Tm}
open Protect Block Ends
open Tail (G)
open Ray (stage develops targets)
variable {l : List Tm}

open Phase (wave Around)
variable {n : Nat}

theorem first (m : y ∈ ball G x (n+1)) :
    y = x ∨ ∃ z, G.Edge x z ∧ y ∈ ball G z n := by
  induction n generalizing y with
  | zero =>
    rcases List.mem_append.mp m with h|h
    · exact .inl (List.mem_singleton.mp h)
    obtain ⟨v,i,e⟩ := List.mem_flatMap.mp h
    exact .inr ⟨_,List.mem_singleton.mp i ▸ e,.head _⟩
  | succ n ih =>
    rcases List.mem_append.mp m with h|h
    · rcases ih h with r|⟨z,e,t⟩
      · exact .inl r
      exact .inr ⟨z,e,grow G (Nat.le_succ _) t⟩
    obtain ⟨v,i,e⟩ := List.mem_flatMap.mp h
    rcases ih i with rfl|⟨z,a,d⟩
    · exact .inr ⟨_,e,center G _ _⟩
    exact .inr ⟨z,a,endStep G d e⟩

theorem reverse (m : y ∈ ball G x n) : stage x n ∈ wave y n := by
  induction n generalizing x y with
  | zero => rw [List.mem_singleton.mp m]; exact .head _
  | succ n ih =>
    rcases first m with rfl|⟨z,e,r⟩
    · exact List.mem_flatMap.mpr ⟨_,ih (center G _ _),Ray.finite (par_star (par_refl _))⟩
    exact List.mem_flatMap.mpr
      ⟨_,ih r,Ray.finite (par_star (Ray.tracks (step_imp_par (Ray.single e)) n))⟩

theorem avoidsPhase (u : Tm) : Almost (fun t => Periodic t → ¬ Around t u) := by
  by_cases e : Periodic u
  · obtain ⟨k,q⟩ := e
    refine ⟨(List.range (k+1)).map (stage u),fun t d p a => ?_⟩
    obtain ⟨i,g⟩ := a.rev p
    obtain ⟨j,r,v⟩ := hit q i
    exact d (List.mem_map.mpr ⟨j,r,v.symm.trans g⟩)
  refine ⟨[],?_⟩
  rintro t _ ⟨k,p⟩ ⟨i,rfl⟩
  exact e ⟨k,Phase.shift p i⟩

theorem farBack (l : List Tm) (n : Nat) :
    Almost (fun t => Periodic t → ∀ u ∈ l, u ∉ ball G t n) := by
  have j := Almost.all (l := l.flatMap (fun y => wave y n))
    (P := fun y t => Periodic t → ¬ Around t y) fun y _ => avoidsPhase y
  exact j.imp fun _ h p y i m =>
    h _ (List.mem_flatMap.mpr ⟨y,i,reverse m⟩) p ⟨n,rfl⟩

def Deep (x : Tm) := ∃ l : List Tm,
  (∀ t, Root.Member x t → ∃ u ∈ l, Path Head t u) ∧
  ∀ n : Nat, ∃ t, Root.Member x t ∧ ∀ u ∈ l, u ∉ ball G t n

theorem deep (d : Infinite x) (a : Caught x) : Deep x := by
  obtain ⟨l,h⟩ := a
  refine ⟨l,h,fun n => ?_⟩
  obtain ⟨m,f⟩ := farBack l n
  obtain ⟨t,e,p,k⟩ := d m
  exact ⟨t,⟨e,p⟩,f t k p⟩

end FrontierResearch.Count
