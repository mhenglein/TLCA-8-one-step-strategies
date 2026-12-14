import FrontierResearch.LayersGeoDistance

/-! In a separated fork, hits on either axis are close to the corner.
Every middle row must have a hit, always within a fixed band. -/
namespace FrontierResearch.Layers.Geo
open Beta Cofinal Strategy Protect Block Ends
open Tail (G)
open Ray (stage)
open Sources (Many Pred)
open Boundary (image)
open Context (Span)
open Sync (Near)
variable {x y z t s u v a b : Tm} {i j n m c : Nat} {l d : List Tm}
variable {w : Nat → Nat → Tm}

def Separated (l : List Tm) (a b : Tm) :=
  ∀ u, Periodic u → u ∉ l → Avoid l u a → Avoid l u b → False

theorem segment {f : Nat → Tm} (e : ∀ k, Par (f k) (f (k+1))) (b : i ≤ j) :
    Span (j-i) (f i) (f j) := by
  induction b with
  | refl => rw [Nat.sub_self]; exact .nil _
  | @step k h ih =>
    rw [Nat.succ_sub h, Nat.succ_eq_add_one, Nat.add_comm (k-i)]
    exact ih.trans (.cons (e k) (.nil _))

theorem fromZero {f : Nat → Tm} (e : ∀ k, Par (f k) (f (k+1))) (j : Nat) :
    Span j (f 0) (f j) := segment e (Nat.zero_le _)

theorem travel {f : Nat → Tm} (e : ∀ k, Par (f k) (f (k+1)))
    (h : ∀ k ≤ j, f k ∉ image l) : Avoid l (f 0) (f j) := by
  induction j with
  | zero => exact .nil _
  | succ j ih =>
    exact (ih fun k b => h k (by omega)).trans
      (Boundary.serial (e j) (h _ (Nat.le_refl _)))

theorem across (g : Grid w n a b) (p : i ≤ n) : Span (n-i) (w i 0) a := by
  rw [← g.first]
  exact segment (fun k => g.hori k 0) p

theorem up (g : Grid w n a b) (p : j ≤ n) : Span (n-j) (w 0 j) b := by
  rw [← g.second]
  exact segment (g.vert 0) p

theorem band (g : Grid w n a b) (ha : Ring x n a) (hb : Ring x n b)
    (p : Bounded x c d) (u : i ≤ n) (v : j ≤ n) (h : w i j ∈ d) :
    i ≤ j+c ∧ j ≤ i+c := by
  have e := (spanNear (across g u)).reverse.trans (spanNear (fromZero (g.vert i) j))
  have f := (spanNear (up g v)).reverse.trans (spanNear (fromZero (fun k => g.hori k j) i))
  have := ha.cost p e h
  have := hb.cost p f h
  omega

theorem corner (g : Grid w n a b) (sep : Separated l a b)
    (ha : Ring x n a) (hb : Ring x n b) (p : Bounded x c (image l)) :
    ∃ t ∈ image l, Near c (w 0 0) t := by
  apply Classical.byContradiction
  intro missing
  have hor (i) (u : i ≤ n) : w i 0 ∉ image l := by
    intro h
    have f := (band g ha hb p u (Nat.zero_le n) h).1
    exact missing ⟨_,h,widen (spanNear (fromZero (fun k => g.hori k 0) i)) (by omega)⟩
  have ver (j) (v : j ≤ n) : w 0 j ∉ image l := by
    intro h
    have f := (band g ha hb p (Nat.zero_le n) v h).2
    exact missing ⟨_,h,widen (spanNear (fromZero (g.vert 0) j)) (by omega)⟩
  apply sep _ (g.periodic 0 (Nat.zero_le n)) (Boundary.out (hor 0 (Nat.zero_le n)))
  · rw [← g.first]
    exact travel (fun k => g.hori k 0) hor
  rw [← g.second]
  exact travel (g.vert 0) ver

theorem shortPath (r : Ring x n t) (p : Bounded x c (image l))
    (h : Near 0 t y) (s : Span i u y) (b : i+c < n) : Avoid l u y := by
  induction s with
  | nil => exact .nil _
  | @cons u v y i a s ih =>
    have out : v ∉ image l := by
      intro e
      have := r.cost p (h.trans (spanNear s).reverse) e
      omega
    exact (Boundary.serial a out).trans (ih h (by omega))

/-- A clear row would give access to both targets from its periodic
start. The last leg runs backwards up to a rotation of b. -/
theorem rowHit (g : Grid w n a b) (sep : Separated l a b)
    (ha : Ring x n a) (hb : Ring x n b) (pb : Periodic b)
    (p : Bounded x c (image l)) (lo : c < i) (hi : i+c < n) :
    ∃ j ≤ n, w i j ∈ image l := by
  apply Classical.byContradiction
  intro miss
  have u : i ≤ n := by omega
  have ok : ∀ j ≤ n, w i j ∉ image l := fun j v h => miss ⟨j,v,h⟩
  have clearB : Boundary.Clear l b := by
    intro k h
    have := hb.cost p (around b k) h
    omega
  have rev : Span i (w i n) (stage b i) := by
    rw [← g.second]
    exact Sync.turn (fromZero (fun k => g.hori k n) i)
  apply sep _ (g.periodic _ u) (Boundary.out (ok 0 (Nat.zero_le _)))
  · exact shortPath ha p (around a 0) (across g u) (by omega)
  exact ((travel (g.vert i) ok).trans (shortPath hb p (around b i) rev hi)).trans
    (Boundary.phase pb clearB i).2.2.2

end FrontierResearch.Layers.Geo
