import FrontierResearch.ForcedShape

/-! Peeling keeps the entire argument. A weak head path from every reduct visits the same point. -/
namespace FrontierResearch.Forced
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
open Ray (stage)
open Root (Member)
open Diagonal (size Closed ClosedAt)
open Delay (constSub anyScope)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v w a b t f g : Tm} {n m k i j : Nat} {l d : List Tm}

theorem runQ (m i x) :
    Path (fun a b => Head a b ∧ size x ≤ size a ∧ a ≠ hit m) (Q m i ⬝ x) (x ⬝ K m) := by
  have out (j) : Q m j ⬝ x ≠ hit m := by simp [Q,push,hit,point,layers,E]
  induction i with
  | zero =>
    refine .cons ⟨.left (lastQ m).head,by rw [size]; omega,out _⟩
      (.one ⟨endQ m x,by rw [size]; omega,?_⟩)
    simp [last,hit,point,layers,E,V,push]
  | succ i ih => exact .cons ⟨.left (skipQ m i).head,by rw [size]; omega,out _⟩ ih

theorem onLeft (p : Path Head x y) (a) : Path Head (x ⬝ a) (y ⬝ a) := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (.left e) ih

theorem Stack.caught (s : Stack m x) : Path Head (x ⬝ K m) (hit m) := by
  induction s with
  | @bare i h => exact onLeft (basePath m i) _
  | more p ih =>
    exact .cons (peelE _ p.closed) (((runQ _ _ _).map fun _ _ e => e.1).trans ih)

theorem Form.caught (s : Form m x) : Path Head x (hit m) := by
  cases s with
  | outer p => exact p.caught
  | queue _ p => exact ((runQ _ _ _).map fun _ _ e => e.1).trans p.caught
  | ready p => exact .cons (endQ _ _) p.caught

theorem trap (m) : Traps (hit m) [hit m] := by
  intro t p u g
  have a := (reaches G p.2.recurs p.1).trans (g.map fun _ _ e => e.1)
  exact ⟨_,.head _,(shape a).caught⟩

theorem member (p : i ≤ m+2) (n) : Member (hit m) (point m n i) := by
  have g : Stack m (layers m (n+1) (U m i)) := by
    suffices ∀ j, Stack m (layers m j (U m i)) from this _
    intro j
    induction j with
    | zero => exact .bare p
    | succ j ih => exact .more ih
  exact ⟨sym G (down G (headRed g.caught)),_,periodic p _⟩

theorem large (m n i) : n < size (point m n i) := by
  have := (bounds m (n+1) (U m i)).1
  rw [point,size]
  omega

theorem infinite (m) : Infinite (hit m) := by
  intro l
  obtain ⟨n,g⟩ := limit l
  have e := member (m := m) (Nat.le_refl _) n
  exact ⟨_,e.1,e.2,fun j => Nat.lt_asymm (large _ _ _) (g _ j)⟩

end FrontierResearch.Forced
