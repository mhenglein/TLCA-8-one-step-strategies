import FrontierResearch.ForcedLayers

/-! A layer peels in the same number of steps as the base grows. The penultimate binder supplies K to the last. -/
namespace FrontierResearch.Forced
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
open Ray (stage)
open Root (Member)
open Diagonal (size Closed ClosedAt)
open Delay (constSub anyScope)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v w a b t f g : Tm} {n m k i j : Nat} {l d : List Tm}

def selector := lam (lam (var 0 ⬝ var 1))
def K (m) := binders m selector
def Q (m i) := push (binders i selector) (K m) (i+1)
def last (m) := lam (var 0 ⬝ K m)
def point (m n i) := layers m (n+1) (U m i) ⬝ K m
def hit (m) := point m 0 (m+2)

theorem closedSelector : Closed selector := by simp [Closed,ClosedAt,selector]
theorem normalSelector : Normal selector := ⟨rfl,rfl⟩
theorem closedK (m) : Closed (K m) := closedBind closedSelector _
theorem normalK (m) : Normal (K m) := normalBind normalSelector _

theorem skipQ (m i) : Sole (Q m (i+1)) (Q m i) :=
  skip normalSelector closedSelector (normalK _) _ _

theorem lastQ (m) : Sole (Q m 0) (last m) := by
  have h := Sole.root normalSelector (normalK m)
  change Sole (Q m 0) (lam (var 0 ⬝ shift 1 (K m))) at h
  rwa [Numerals.shift_closed (closedK m)] at h

theorem peelE (m) (p : Closed x) : Head (E m x ⬝ K m) (Q m m ⬝ x) := by
  have e : Head (E m x ⬝ K m) (subst (betaSub (K m)) (V 0 (m+1)) ⬝
    subst (betaSub (K m)) x) := .root _ _
  rw [replaceV,constSub p] at e
  exact e

theorem devE (m) (p : Closed (star x)) : star (E m x ⬝ K m) = Q m m ⬝ star x := by
  unfold E
  rw [star,star,(normalV _ _).2,(normalK m).2,beta,subst,replaceV,constSub p]
  · rfl
  exact neutral _ _

theorem endQ (m x) : Head (last m ⬝ x) (x ⬝ K m) := by
  have e : Head (last m ⬝ x) (x ⬝ subst (betaSub x) (K m)) := .root _ _
  rwa [constSub (closedK _)] at e

theorem devLast (m x) : star (last m ⬝ x) = star x ⬝ K m := by
  change star x ⬝ subst (betaSub (star x)) (star (K m)) = _
  rw [(normalK _).2,constSub (closedK _)]

theorem Sole.follow (s : Sole x y) (a) : star (x ⬝ a) = y ⬝ star a := by
  cases s.head <;> rw [star,s.dev] <;> simp

theorem devQ (m i x) : stage (Q m i ⬝ x) (i+2) = stage x (i+2) ⬝ K m := by
  induction i generalizing x with
  | zero =>
    rw [first,(lastQ m).follow]
    exact devLast m (star x)
  | succ i ih =>
    rw [first,(skipQ m i).follow,ih,← first]

theorem periodic (h : i ≤ m+2) (n) : Period (point m n i) (m+2) := by
  have p : Closed (stage (layers m n (U m i)) 1) := by
    rw [devLayers]
    apply closedLayers
    change Closed (star (U m i))
    cases i with
    | zero => rw [(final m).dev]; exact closedE (closedU _ _)
    | succ i => rw [(earlier m i).dev]; exact closedU _ _
  change Closed (star (layers m n (U m i))) at p
  unfold Period point
  rw [layers,first,devE _ p,devQ,← first,reachesLayer h]

end FrontierResearch.Forced
