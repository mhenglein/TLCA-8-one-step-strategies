import FrontierResearch.LayersFork
import FrontierResearch.LayersComm
import FrontierResearch.LayersTime
import FrontierResearch.LayersObs
import FrontierResearch.LayersSep

/-! The arrays required by the geometric argument, for the original
parallel beta relation. The interior is allowed to leave periodic terms. -/
namespace FrontierResearch.Layers
open Beta FrontierResearch.Layers.LT Block
variable {w : Timed} {n K : Nat}

theorem split_rep (h : split w) (c : Bool) (i : Nat) :
    split (rep (round c) w i) := by
  induction i with
  | zero => exact h
  | succ i ih => exact split_round _ ih

theorem slide (h : split w) (j : Nat) :
    rep (round false) (round true w) j = round true (rep (round false) w j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [rep,ih,rounds_commute (split_rep h false j)]

theorem square_right (h : split w) (i j : Nat) :
    square w (i+1) j = round true (square w i j) :=
  slide (split_rep h true i) j

def array (w : Timed) (i j : Nat) := (square w i j).erase

theorem array_hori (h : split w) (i j : Nat) :
    Par (array w i j) (array w (i+1) j) := by
  unfold array
  rw [square_right h]
  exact dev_par _ _ _ _

theorem array_vert (w : Timed) (i j : Nat) :
    Par (array w i j) (array w i (j+1)) :=
  dev_par Mark.mix Mark.next (select false) (square w i j)

/-- The two parameters of the row theorem are the independent round
counts. The row bound sees neither incoming budgets nor binder names
beyond those in the unlabelled corner term. -/
theorem grids : Grids := by
  obtain ⟨B,bound⟩ := separation
  refine ⟨B,fun _x _a _b n K _px pa pb p q => ?_⟩
  obtain ⟨w,h,f,a,b,r⟩ := fork pa pb p q
  refine ⟨array w,⟨array_hori h,array_vert w,?_,?_,?_⟩,?_⟩
  · exact (point_round true w n).trans a
  · exact (point_round false w n).trans b
  · intro i hi
    change Periodic (rep (round true) w i).erase
    rw [point_round]
    exact r i hi
  · obtain ⟨L,R,read⟩ := observation K
    obtain ⟨key,e,u⟩ := bound K L R w
    have sizes (i j) : observe (L i) (R j) w = min K (nodes (array w i j)) :=
      let ⟨p,q⟩ := timings w h f i j
      read i j _ _ p q
    exact ⟨key,e,fun i j eq m => (sizes i m).symm.trans ((u i j eq m).trans (sizes j m))⟩

end FrontierResearch.Layers
