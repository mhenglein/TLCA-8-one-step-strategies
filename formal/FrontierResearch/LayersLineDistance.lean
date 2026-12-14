import FrontierResearch.LayersLineCycle

/-! A walk spends one unit on a parallel edge and none on following
the same development cycle. A step can start at any source phase. -/
namespace FrontierResearch.LayersLine
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Diagonal (size ClosedAt Closed)
open Tail (G)
open Ray (stage develops)
open Phase (Around Adj)
open Delay (E closedE swap)
open Root (Member)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v t s : Tm} {i j n k l : Nat} {b c : Bool} {a q r : Int}

def Walk (n : Nat) (x y : Tm) := ∃ t, Phase.Short n x t ∧ Around t y

theorem shiftEdge (p : At q x) (d : Periodic x) (f : At q u) (g : At r v)
    (h : Periodic u) (k : Periodic v) (e : Step u v ∨ Step v u) :
    ∃ w, Adj x w ∧ At r w := by
  obtain ⟨a,m,j⟩ : ∃ a, Adj u a ∧ At r a := by
    rcases e with l|l
    · exact ⟨v,⟨h,k,step_imp_par l⟩,g⟩
    obtain ⟨b,t⟩ := k
    exact ⟨star v,⟨h,⟨b,Phase.shift t 1⟩,par_star (step_imp_par l)⟩,g.next⟩
  obtain ⟨i,rfl⟩ := (sameCycle f p d).mpr rfl
  exact ⟨_,m.track i,j.phase ⟨i,rfl⟩⟩

theorem outward (p : At q x) (d : Periodic x) (e : r = q+1 ∨ q = r+1) :
    ∃ w, Adj x w ∧ At r w := by
  rcases e with rfl|rfl
  · obtain ⟨_,_,f,g,h,k,j⟩ := consecutive q
    exact shiftEdge p d f g h k j
  obtain ⟨_,_,f,g,h,k,j⟩ := consecutive r
  exact shiftEdge p d g f k h j.symm

theorem lower (p : At q x) (h : Phase.Short n x y) :
    ∃ r, At r y ∧ q - n ≤ r ∧ r ≤ q + n := by
  induction h generalizing q with
  | nil => exact ⟨_,p,by omega⟩
  | cons e _ ih =>
    obtain ⟨_,g,l,m⟩ := p.jump e.2.2
    obtain ⟨_,j,u,v⟩ := ih g
    exact ⟨_,j,by omega⟩

theorem distance (p : At q x) (g : At r y) (d : Periodic x) (h : Periodic y) :
    Walk n x y ↔ q - n ≤ r ∧ r ≤ q + n := by
  constructor
  · rintro ⟨t,f,a⟩
    obtain ⟨u,v,k,l⟩ := lower p f
    rw [← (v.phase a).unique g]
    exact ⟨k,l⟩
  intro e
  induction n generalizing q x with
  | zero => exact ⟨_,.nil _ _,(sameCycle p g h).mpr (by omega)⟩
  | succ n ih =>
    by_cases b : r = q
    · exact ⟨_,.nil _ _,(sameCycle p g h).mpr b.symm⟩
    obtain ⟨a,j,k⟩ : ∃ a : Int, (a = q+1 ∨ q = a+1) ∧ a - n ≤ r ∧ r ≤ a + n := by
      by_cases u : q < r
      · exact ⟨q+1,by omega⟩
      exact ⟨q-1,by omega⟩
    obtain ⟨w,t,v⟩ := outward p d j
    obtain ⟨s,z,f⟩ := ih v t.2.1 k
    exact ⟨s,.cons t z,f⟩

theorem isometry (q r n) : Walk n (rep q) (rep r) ↔ q - n ≤ r ∧ r ≤ q + n :=
  distance (repValue q) (repValue r) (repPeriodic q) (repPeriodic r)

theorem allIntegers (q) : Member (rep 0) (rep q) := by
  obtain ⟨t,e,i,f⟩ := (isometry 0 q q.natAbs).mpr (by omega)
  exact ⟨down G ((Phase.red e.path).trans (f ▸ develops t i)),repPeriodic q⟩

theorem covers (m : Member (rep 0) t) : ∃ q, At q t :=
  (repValue 0).reached (reaches G m.2.recurs m.1)

theorem line : (∀ q, Member (rep 0) (rep q)) ∧
    (∀ t, Member (rep 0) t → ∃ q, Around t (rep q)) ∧
    ∀ (q r : Int) (n : Nat), Walk n (rep q) (rep r) ↔ q - n ≤ r ∧ r ≤ q + n := by
  refine ⟨allIntegers,?_,isometry⟩
  intro t m
  obtain ⟨q,p⟩ := covers m
  exact ⟨q,p.onto⟩

/-- Even changing the radius cannot change the middle cycle. -/
theorem midpoint (a : Int) (n : Nat) (m : Member (rep 0) t) :
    (Walk n (rep (a-n)) t ∧ Walk n t (rep (a+n))) ↔ Around t (rep a) := by
  obtain ⟨q,p⟩ := covers m
  rw [distance (repValue _) p (repPeriodic _) m.2, distance p (repValue _) m.2 (repPeriodic _),
    sameCycle p (repValue _) (repPeriodic _)]
  omega

end FrontierResearch.LayersLine
