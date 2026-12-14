import FrontierResearch.SeparatorSize
import FrontierResearch.SourcesCriterion

/-! Keep terms of at least n nodes. The only additional steps we may
forbid go from exactly n to strictly more than n. A test connects two
periodic inputs by restoring one such step in one direction. -/
namespace FrontierResearch.Separator
open Beta Tm Cofinal Strategy Protect Block Ends
open Tail (G)
open Diagonal (size Closed)
open Sources (Many)
open Count (Caught)
open Ends.Root (Member)
open Context (High)
variable {x y z u v a b s t : Tm} {n : Nat} {d : List (Tm × Tm)}

def Rise (n : Nat) (a b : Tm) :=
  Closed a ∧ size a = n ∧ Step a b ∧ n < size b

def Cut (n : Nat) (d : List (Tm × Tm)) := ∀ e ∈ d, Rise n e.1 e.2

/-- As in Avoid we test the source. All destinations in the test
have size at least n independently, including for an empty path. -/
abbrev Way (n : Nat) (d : List (Tm × Tm)) :=
  Path (fun x y => G.Edge x y ∧ n ≤ size x ∧ (x,y) ∉ d)

def Large (n : Nat) (s : Tm) :=
  Closed s ∧ Periodic s ∧ n < size s ∧
    Many (fun u => Periodic u ∧ High (n+1) s u ∧ High (n+1) u s)

def Common (n : Nat) (d : List (Tm × Tm)) (s t : Tm) :=
  Many (fun u => Periodic u ∧ Way n d u s ∧ Way n d u t)

/-- Delete a single further crossing. The two paths are in the
smaller graph already. Only the middle step would use the new edge. -/
def Test :=
  ∀ (n : Nat) (d : List (Tm × Tm)) (a b s t : Tm), Cut n d →
    (a,b) ∈ d → Copies a b → Large n s → Large n t →
    Way n d s a → Way n d b t → ¬ Way n d a b → Common n d s t

theorem strictPath (c : Cut n d) (r : High (n+1) u v) : Way n d u v := by
  refine r.map fun i j h => ⟨h.1,Nat.le_of_succ_le h.2,fun m => ?_⟩
  have k : size i = n := (c (i,j) m).2.1
  have := h.2
  omega

theorem largePath (c : Cut n d) (p : Large n s) (r : Way n d s t) :
    Common n d s t := by
  intro l
  obtain ⟨u,i,h,_,w⟩ := p.2.2.2 l
  have q := strictPath c w
  exact ⟨u,i,h,q,q.trans r⟩

theorem red (r : Way n d x y) : G.Red x y := r.map fun _ _ h => h.1

theorem restore (r : Way n ((a,b)::d) x y) : Way n d x y :=
  r.map fun _ _ h => ⟨h.1,h.2.1,fun i => h.2.2 (.tail _ i)⟩

theorem separate (r : Way n d x y) :
    Way n ((a,b)::d) x y ∨ (Way n ((a,b)::d) x a ∧ Way n ((a,b)::d) b y) := by
  induction r with
  | nil => exact .inl (.nil _)
  | @cons i j k e _ ih =>
    by_cases h : (i,j) = (a,b)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact .inr ⟨.nil _,ih.elim id And.right⟩
    have f : G.Edge i j ∧ n ≤ size i ∧ (i,j) ∉ (a,b)::d :=
      ⟨e.1,e.2.1,fun m => e.2.2 ((List.mem_cons.mp m).resolve_left h)⟩
    exact ih.elim (fun p => .inl (.cons f p)) (fun p => .inr ⟨.cons f p.1,p.2⟩)

theorem directed (h : Test) (c : Cut n ((a,b)::d)) (p : Large n s) (q : Large n t)
    (r : Way n d s t) : Common n ((a,b)::d) s t := by
  rcases separate (a := a) (b := b) r with k|⟨u,v⟩
  · exact largePath c p k
  by_cases e : Way n ((a,b)::d) a b
  · exact largePath c p (u.trans (e.trans v))
  obtain ⟨_,eq,g,l⟩ : Rise n a b := c (a,b) (.head _)
  exact h _ _ _ _ _ _ c (.head _) (grows g (eq ▸ l)) p q u v e

end FrontierResearch.Separator
