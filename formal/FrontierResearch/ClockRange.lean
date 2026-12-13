import FrontierResearch.ClockCode
import FrontierResearch.ProperLimits

/-! Exact preservation of conversion under the tag. The same class
contains arbitrarily high counter states even for normal payloads. -/
namespace FrontierResearch.Clock
open Beta Tm Strategy Enumeration Strict DirectedBeta Eff Diagonal
variable {x y : Tm}

abbrev box := tag G

theorem into (x) : Tagged (box x) := ⟨x,.nil _⟩

theorem inject {c d} (e : tag c x = tag d y) : x = y :=
  congrArg value e

theorem faithful : Converts (box x) (box y) ↔ Converts x y := by
  refine ⟨payload,fun m => ?_⟩
  obtain ⟨z,a,b⟩ := joined m
  exact (converted (both (.refl G) a)).trans (graph.reverse (converted (both (.refl G) b)))

theorem closed (e : Closed x) : Closed (box x) :=
  ⟨⟨Nat.zero_lt_succ _,by simp [G,D,R,I,ClosedAt]⟩,weaken e⟩

theorem returns (e : RecurrentTerm x) : RecurrentTerm (box x) := by
  intro t h
  obtain ⟨c,v,rfl,r,s⟩ := splitPath h
  exact both (recurrent _ r) (e _ s)

theorem fork (e : Proper.Fork x) : Proper.Fork (box x) := by
  obtain ⟨u,v,⟨r,a⟩,⟨s,b⟩,k⟩ := e
  exact ⟨box u,box v,⟨right _ r,fun h => a (inject h)⟩,
    ⟨right _ s,fun h => b (inject h)⟩,fun h => k (inject h)⟩

theorem pair (e : Proper.Pair x y) : Proper.Pair (box x) (box y) := by
  obtain ⟨a,b,r,s,u,v,d⟩ := e
  exact ⟨closed a,closed b,returns r,returns s,fork u,fork v,fun h => d (inject h)⟩

theorem infinite (x) : ∃ u : Nat → Tm, (∀ i, Multi (box x) (u i) ∧ Multi (u i) (box x)) ∧
    ∀ i j, u i = u j → i = j := by
  refine ⟨fun i => tag (tick i) x,fun i =>
    ⟨both (start i) (.refl _),both (recurrent _ (start i)) (.refl _)⟩,?_⟩
  intro i j e
  exact different (congrArg clock e)

theorem outside {u v} (r : RecurrentTerm (app u v)) : ¬ Tagged (app u v) := by
  rintro ⟨t,e⟩
  obtain ⟨z,a,b⟩ := joined e
  obtain ⟨w,rfl,_⟩ := unLam b
  obtain ⟨_,k,_⟩ := unLam (r _ a)
  cases k

theorem against {t} (d : Switch.Decider t) :
    ∃ x y, Proper.Pair (box x) (box y) ∧
      (Converts (box x) (box y) ↔ t (box x) (box y) = false) := by
  have e : Switch.Decider (fun x y => t (box x) (box y)) :=
    fun a b => d (tagCode (C.const _ G) a) (tagCode (C.const _ G) b)
  obtain ⟨x,y,p,m⟩ := Proper.against (t := fun x y => t (box x) (box y)) e
  exact ⟨x,y,pair p,faithful.trans m⟩

theorem alsoOutside {t} (d : Switch.Decider t) :
    ∃ x y, Proper.Pair x y ∧ ¬ Tagged x ∧ ¬ Tagged y ∧
      (Converts x y ↔ t x y = false) := by
  obtain ⟨a,n,⟨c,e,r,s,_,_,k⟩,m⟩ := Switch.againstAt d
  exact ⟨Switch.left a n,Switch.right a n,
    ⟨c,e,r,s,Proper.changing _ _ _ _,Proper.changing _ _ _ _,k⟩,
    outside r,outside s,m⟩

end FrontierResearch.Clock
