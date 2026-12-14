import FrontierResearch.LinearSuffix

/-! Large targets. Each stack can add and remove layers strictly above the cut. -/
namespace FrontierResearch.Linear
open Beta Tm Cofinal Strategy Protect Block Ends
open Diagonal (size Closed ClosedAt)
open Context (High)
open Forced (Normal Sole E K layers)
open Delay (anyScope constSub)
open Separator (Way Large Common)
local infixl:70 " ⬝ " => Tm.app
variable {x y z a b : Tm} {r i k : Nat}

theorem byFunction (h : High k x y) (a) :
    High (k + size a + 1) (x ⬝ a) (y ⬝ a) := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih =>
    exact .cons ⟨Ray.edge (.appLeft (Ray.single e.1)),by rw [size]; have := e.2; omega⟩ ih

theorem prepare (i) : High 16 (nest H core i) (L i) := by
  induction i with
  | zero => exact .nil _
  | succ i ih =>
    have s : Step (H ⬝ L i) (L (i+1)) := by
      have p := Step.root (lam (var 1 ⬝ var 0)) (L i)
      change Step (H ⬝ L i) (wrap (shift 1 (L i))) at p
      rwa [Numerals.shift_closed (closedL _)] at p
    exact (ih.right H).trans (.one ⟨Ray.edge s,by rw [size,sizeL]; omega⟩)

theorem approach (r) : High (29 + 2*r) (base r) (L r ⬝ A r) := by
  have h := byFunction (prepare r) (A r)
  rw [sizeA,show 16 + (12 + 2*r) + 1 = 29 + 2*r by omega] at h
  exact .cons ⟨Ray.edge (.appLeft (launch r).head.step),by rw [sizeBase]; omega⟩ h

theorem finish (r i) : High (28 + 2*r) (L i ⬝ A r) (E 0 (base r)) := by
  induction i with
  | zero =>
    exact .one ⟨Ray.edge (produce r).head.step,by rw [size,sizeL,sizeA]; omega⟩
  | succ i ih =>
    exact .cons ⟨Ray.edge (unwind (closedL i) (A r)),by rw [size,sizeL,sizeA]; omega⟩ ih

theorem addLayer (p : High k x y) : High (k+5) (E 0 x) (E 0 y) := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih =>
    exact .cons ⟨Ray.edge (.lam (.appRight (Ray.single e.1))),
      by rw [sizeE]; have := e.2; omega⟩ ih

theorem grow (r i) : High (floorSize r + 1) (stack r i) (stack r (i+1)) := by
  have h : High (28 + 2*r) (base r) (E 0 (base r)) :=
    ((approach r).map fun _ _ e => ⟨e.1,by have := e.2; omega⟩).trans (finish r r)
  have p (j) : High (28 + 2*r + 5) (layers 0 (j+1) (base r))
      (layers 0 (j+2) (base r)) := by
    induction j with
    | zero => exact addLayer h
    | succ _ ih =>
      exact ih.mapSize (E 0) (fun e => .lam (.appRight e)) (fun _ => by rw [sizeE]; omega)
  exact (byFunction (p i) (K 0)).map fun _ _ e => ⟨e.1,
    by have := e.2; rw [show size (K 0) = 5 by rfl] at this; unfold floorSize; omega⟩

theorem back (p : 2 ≤ r) (i) : High (floorSize r + 1) (stack r (i+1)) (stack r i) :=
  Forced.peel (Forced.closedLayers (closedBase r) 0 (i+1))
    (Nat.le_trans (by rw [sizeBase,floorSize]; omega) (Forced.bounds _ _ _).2) 0 1

theorem live (p : 2 ≤ r) (i) : Large (floorSize r) (stack r i) := by
  refine ⟨⟨Forced.closedLayers (closedBase _) _ _,Forced.closedK _⟩,
    ⟨2,cycle r i (by omega)⟩,by rw [sizeStack,floorSize]; omega,fun l => ?_⟩
  obtain ⟨n,b⟩ := Context.limit l
  have many (j) : High (floorSize r+1) (stack r i) (stack r (i+j)) ∧
      High (floorSize r+1) (stack r (i+j)) (stack r i) := by
    induction j with
    | zero => exact ⟨.nil _,.nil _⟩
    | succ j ih => exact ⟨ih.1.trans (grow _ _),(back p _).trans ih.2⟩
  refine ⟨stack r (i+n),?_,⟨2,cycle r (i+n) (by omega)⟩,many n⟩
  intro m
  have t := b _ m
  rw [sizeStack] at t
  omega

theorem prefixPath (p : 2 ≤ r) : Way (floorSize r) (cut r) (stack r 1) (U r r) := by
  have j : floorSize r+1 ≤ size (base r) := by rw [sizeBase,floorSize]; omega
  apply Separator.strictPath (valid r)
  refine (Forced.peel (closedBase r) j 0 2).trans ?_
  have h := byFunction (approach r) (K 0)
  rwa [show (29 + 2*r + size (K 0) + 1) = floorSize r + 1 by
    rw [show size (K 0) = 5 by rfl,floorSize]; omega] at h

end FrontierResearch.Linear
