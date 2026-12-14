import FrontierResearch.NamesEquivalence
import FrontierResearch.PeakTerms

/-! Two distinct root phases in one finite class. Delaying the very
same input set changes the chosen name but never gives both. -/
namespace FrontierResearch.Names
open Beta Tm Strategy Cofinal Protect Block Eff Anchors
open Tail (G dev)
open Ray (stage targets develops)
open Ends (Infinite EscapeAt)
open Ends.Root (Member Stable)

variable {x y z u v t g f b : Tm} {A : Tm → Prop} {l m : List Tm} {i j : Nat}

open Peak (six)

def phases := (List.range 6).map (stage six)

theorem finiteSix : ¬ Infinite six := by
  have closed : ∀ x ∈ phases, ∀ t ∈ steps x, t ∈ phases := by decide
  have trapped (t) (r : G.Red six t) : t ∈ phases := by
    apply r.snocInd (motive := fun v => v ∈ phases) (by decide)
    intro u v _ h b
    exact closed u h v ((mem_steps_iff_step _ _).mpr (Ray.single b))
  intro b
  obtain ⟨t,s,p,n⟩ := b phases
  exact n (trapped t (reaches G p.recurs s))

theorem twoRoots : ∃ i l x y, Report l i ∧ x ∈ l ∧ root x = true ∧ MinRoot l y ∧ x ≠ y := by
  have h : Period six 5 := rfl
  obtain ⟨i,l,m,b⟩ := report ⟨5,h⟩ finiteSix
  have a (n : Nat) := (members b m (stage six n)).mpr
    ⟨down G (develops _ _),5,Phase.shift h n⟩
  have d : stage six 2 ≠ stage six 5 := by decide
  obtain ⟨y,k⟩ := smallest (a 2) rfl
  by_cases e : stage six 2 = y
  · exact ⟨i,l,_,y,b,a 5,rfl,k,fun w => d (e.trans w.symm)⟩
  exact ⟨i,l,_,y,b,a 2,rfl,k,e⟩

def delayed (x : Tm) (k : Nat) : Recognizer (fun t => t = x) where
  check t := {
    test := fun n => decide (t = x) && decide (k ≤ n)
    sound := fun _ e => of_decide_eq_true (Bool.and_eq_true_iff.mp e).1
    full := fun h => ⟨k,fun _ g => by simp [h,g]⟩ }
  code t n := (t.eq (C.const _ x)).and ((C.const _ k).le n)

theorem timing : ∃ x y k, x ≠ y ∧ Periodic x ∧ Periodic y ∧ root x = true ∧ root y = true ∧
    Same G x y ∧ Merge (delayed x 0) x ∧ ¬ Merge (delayed x 0) y ∧
    Merge (delayed x k) y ∧ ¬ Merge (delayed x k) x := by
  obtain ⟨i,l,x,y,h,m,r,b,d⟩ := twoRoots
  have p := ((members h m _).mp m).2
  obtain ⟨s,q⟩ := (members h m _).mp b.1
  have a : Merge (delayed x 0) x :=
    .inl ⟨0,by simp [delayed],by simp⟩
  have z : Merge (delayed x (i+1)) y := by
    refine .inr ⟨i,l,h,b,fun v _ j k => ?_⟩
    have n := Nat.not_le_of_lt (List.mem_range.mp k)
    simp [delayed,n]
  have c : Unique (fun t => t = x) := fun _ _ _ _ f g _ => f.trans g.symm
  exact ⟨x,y,i+1,d,p,q,r,b.2.1,s,a,fun f => d (mergedUnique c _ x y p q a f s),
    z,fun f => d (mergedUnique c _ x y p q f z s)⟩

end FrontierResearch.Names
