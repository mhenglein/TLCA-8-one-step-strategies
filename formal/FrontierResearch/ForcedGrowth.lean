import FrontierResearch.ForcedTrap

/-! A growing stack under the first lambda supplies arbitrarily many periodic targets. Large existing layers protect the growth. -/
namespace FrontierResearch.Forced
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
open Ray (stage)
open Root (Member)
open Diagonal (size Closed ClosedAt)
open Delay (constSub anyScope)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v w a b t f g : Tm} {n m k i j : Nat} {l d : List Tm}

theorem inside (m) (r : G.Red x y) : G.Red (E m x) (E m y) :=
  toPath (.lam (.app (.refl _) (ofPath r)))

theorem grow (p : Stack m x) : G.Red (B m) x := by
  induction p with
  | bare h => exact headRed (toPhase m h)
  | more _ ih => exact (headRed (basePath m (m+2))).trans (inside m ih)

theorem wide (m) : Wide (hit m) := by
  intro l
  obtain ⟨n,g⟩ := limit l
  have s : Stack m (layers m n (B m)) := by
    clear g
    induction n with
    | zero => exact .bare (Nat.le_refl _)
    | succ _ ih => exact .more ih
  have e := member (m := m) (Nat.le_refl _) n
  refine ⟨_,?_,e.2,fun i => Nat.lt_asymm (large _ _ _) (g _ i)⟩
  exact raise (pathMap (E m) (fun h => .lam (.appRight h)) (ofPath (grow s))) _

theorem under (m n) (r : G.Red x y) : High n (layers m n x) (layers m n y) := by
  induction r with
  | nil => exact .nil _
  | @cons a b _ e _ ih =>
    have step (j) : Step (layers m j a) (layers m j b) := by
      induction j with
      | zero => exact Ray.single e
      | succ _ p => exact .lam (.appRight p)
    exact .cons ⟨Ray.edge (step n),(bounds m n a).1⟩ ih

theorem peel (p : Closed x) (h : k ≤ size x) (m n) :
    High k (layers m n x ⬝ K m) (x ⬝ K m) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have b := Nat.le_trans h (bounds m n x).2
    refine .cons ⟨Ray.edge (peelE m (closedLayers p m n)).step,?_⟩
      (((runQ m m _).map fun _ _ e => ⟨Ray.edge e.1.step,Nat.le_trans b e.2.1⟩).trans ih)
    rw [size,layers,E,size,size]
    omega

theorem target (s : Stack m x) (b : k ≤ size x) :
    High k (point m k (m+2)) (x ⬝ K m) := by
  have p := (under m (k+1) (grow s)).left (K m)
  exact (p.map fun _ _ e => ⟨e.1,Nat.le_trans (Nat.le_succ _) e.2⟩).trans
    (peel s.closed b m (k+1))

theorem firstQ (s : Stack m x) (b : k ≤ size x) :
    High k (point m k (m+2)) (Q m m ⬝ x) := by
  have z : k ≤ size (E m x) := by rw [E,size,size]; omega
  have p := target (.more s) z
  exact p.trans (.one ⟨Ray.edge (peelE m s.closed).step,by rw [size]; omega⟩)

theorem reachQ (s : Stack m x) (b : k ≤ size x) (h : i ≤ m) :
    High k (point m k (m+2)) (Q m i ⬝ x) := by
  have r : G.Red (Q m m) (Q m i) := by
    suffices ∀ j, i ≤ j → G.Red (Q m j) (Q m i) from this _ h
    intro j g
    induction g with
    | refl => exact .nil _
    | step _ ih => exact .cons (Ray.edge (skipQ _ _).head.step) ih
  exact (firstQ s b).trans (byRight r b)

end FrontierResearch.Forced
