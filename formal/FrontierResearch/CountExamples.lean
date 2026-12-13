import FrontierResearch.CountTrap
import FrontierResearch.EndChainTail

/-! Both sides of the internal finiteness test occur on closed terms
fixed by a single development. Neither test by itself refutes (E). -/
namespace FrontierResearch.Count
open Beta Tm Cofinal Strategy
variable {x y z u v w a b t : Tm}
open Protect Block Ends
open Tail (G)
open Ray (stage develops targets)
variable {l : List Tm}

open Diagonal Chain
open Ray (chain)
open Clock (I)
local infixl:70 " ⬝ " => Tm.app

def W := lam (lam (var 1 ⬝ var 1 ⬝ var 0))
def L := lam (W ⬝ W ⬝ var 0)

def last : Tm → Tm
  | app _ a => a
  | _ => I

theorem copy (t : Tm) : star (L ⬝ t) = L ⬝ star t := rfl

theorem wide : Closed (L ⬝ point 0) ∧ Periodic (L ⬝ point 0) ∧ Wide (L ⬝ point 0) := by
  refine ⟨(Proper.least _ _).mpr (by decide),⟨0,rfl⟩,fun l => ?_⟩
  obtain ⟨n,g⟩ := cutoff (l.map last)
  have p := reaches G (member n).2.recurs (member n).1
  refine ⟨_,pathMap (app L) Inner.right (ofPath p),⟨0,?_⟩,fun m => ?_⟩
  · change star (L ⬝ point n) = _
    rw [copy,Block.fixed]
  exact (g n (Nat.le_refl _)).1 (List.mem_map.mpr ⟨_,m,rfl⟩)

theorem rightPath (r : Path Inner x y) : G.Red (last x) (last y) := by
  induction r with
  | nil => exact .nil _
  | cons e _ ih =>
    cases e with
    | lam | left => exact ih
    | right s => exact .cons (Ray.edge s) ih

theorem bottom (r : G.Red I u) : u = I := by
  apply r.snocInd (motive := fun v => v = I) rfl
  rintro _ _ _ rfl e
  exact identity (step_imp_par (Ray.single e))

theorem monotone (r : G.Red x y) (j : Nat) : G.Red (stage x j) (stage y j) := by
  induction r with
  | nil => exact .nil _
  | cons e _ ih =>
    exact (toPath (par_imp_multi (Ray.tracks (step_imp_par (Ray.single e)) j))).trans ih

theorem lengthBound {n j} (a : stage (chain n) j = I) : n ≤ j := by
  induction j generalizing n with
  | zero =>
    cases n with
    | zero => exact Nat.le_refl _
    | succ => cases a
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.add_comm j 1,Ray.add] at a
      change stage (star (chain (n+1))) j = I at a
      rw [Ray.shrink] at a
      exact Nat.succ_le_succ (ih a)

theorem narrowChain : Narrow (point 0) := by
  intro u r h
  have all (t) (s : Path Inner u t) (p : Periodic t) :=
    classify (down G (r.trans (insideRed s))) p
  obtain ⟨t,s,p,_⟩ := h []
  obtain ⟨n,rfl⟩ := all t s p
  have a : G.Red (last u) I := by
    apply (rightPath s).trans
    change G.Red (chain (n+1)) I
    suffices ∀ i, G.Red (chain i) I from this _
    intro i
    induction i with
    | zero => exact .nil _
    | succ _ ih => exact .cons (Ray.edge (descend _)) ih
  obtain ⟨j,v⟩ := Seal.eventually a
  obtain ⟨t,f,d,k⟩ := h ((List.range j).map point)
  obtain ⟨i,rfl⟩ := all t f d
  have q := monotone (rightPath f) j
  rw [bottom v] at q
  have g : i+1 ≤ j := lengthBound (bottom q)
  exact k (List.mem_map.mpr ⟨i,List.mem_range.mpr g,rfl⟩)

theorem notCaught : ¬ Caught (point 0) := by
  rintro ⟨l,h⟩
  obtain ⟨n,a⟩ := cutoff l
  obtain ⟨u,m,r⟩ := h _ (member n)
  let P t := ∃ j, n ≤ j ∧ (t = point j ∨ t = middle j)
  have b : P u := by
    apply r.snocInd (motive := P) ⟨n,Nat.le_refl _,.inl rfl⟩
    rintro _ _ _ ⟨j,f,rfl|rfl⟩ e
    · have g : Head (point j) (middle j) := .root _ _
      exact ⟨j,f,.inr (e.unique g)⟩
    have g : Head (middle j) (point (j+1)) := .left (.root _ _)
    exact ⟨j+1,Nat.le.step f,.inl (e.unique g)⟩
  obtain ⟨j,f,rfl|rfl⟩ := b
  · exact (a _ f).1 m
  exact (a _ f).2 m

theorem chainEscape : EscapeAt (point 0) := escape narrowChain notCaught

end FrontierResearch.Count
