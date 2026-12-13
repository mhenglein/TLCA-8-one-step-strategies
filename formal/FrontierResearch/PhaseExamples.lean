import FrontierResearch.PhaseResult

/-! Zero rounds can suffice with distinct phases. Conversely a
parallel edge through periodic points may have no serialization
through periodic points, even at period one. -/
namespace FrontierResearch.Phase
open Beta Strategy Cofinal Protect Tail Block
open Ray (Repeats stage develops)
variable {u v x y z : Tm} {k n : Nat}
open Tm
local infixl:70 " ⬝ " => Tm.app

def body := var 0 ⬝ var 0 ⬝ var 0 ⬝ var 0
def base := lam (lam (lam body))
def a := base ⬝ base ⬝ base ⬝ base
def b := lam (lam body) ⬝ base ⬝ base
def c := lam body ⬝ base

theorem triple : Period a 2 ∧ Period b 2 ∧ a ≠ b ∧ Same G a b := by
  have h : Step a b := .appLeft (.appLeft (.root _ _))
  exact ⟨rfl,rfl,by decide,down G (.one (Ray.edge h))⟩

theorem oneCycle : CycleBound 0 a := by
  have closed : ClosedList [a,b,c] := by
    constructor
    · intro t m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl <;> decide
    intro t m v e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> refine ⟨0,?_⟩ <;>
      unfold a b c base body at * <;>
      repeat' first | decide | cases ‹Par _ _›
  refine ⟨[a],by decide,fun t s p => ⟨a,List.mem_cons_self,?_⟩⟩
  have m := exhaustive closed List.mem_cons_self s p
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨2,rfl⟩
  exact ⟨1,rfl⟩

theorem gain : Distant (fun _ _ => 0) a ∧ ¬ Clock.Tagged a := by
  obtain ⟨p,q,d,h⟩ := triple
  refine ⟨⟨a,b,.refl _,ofPath (reaches G (recurrent q) h),⟨_,p⟩,⟨_,q⟩,d,?_⟩,
    Clock.outside ((DirectedBeta.recurrent _).mpr (recurrent p))⟩
  exact fun _ s t => d ((List.mem_singleton.mp s).symm.trans (List.mem_singleton.mp t))

theorem adjacent : Adj (Block.point 0) (Block.point 1) := by
  have r : Par (Block.part ⬝ Block.part) Block.gate := .beta (par_refl _) (par_refl _)
  exact ⟨⟨0,fixed 0⟩,⟨0,fixed 1⟩,
    .beta (.app r (par_refl (var 0 ⬝ Clock.I))) (par_refl (Ray.chain 1))⟩

theorem transient (e : star x = y) (f : star y = y) (n : x ≠ y) : ¬ Periodic x := by
  rintro ⟨k,p⟩
  have h (i) : stage x (i+1) = y := by
    induction i with
    | zero => exact e
    | succ i ih =>
      change star (stage x (i+1)) = y
      rw [ih,f]
  exact n (Eq.trans (Eq.symm p) (h k))

theorem noFirst (s : Step (Block.point 0) x) : ¬ Periodic x := by
  have h := (mem_steps_iff_step _ _).mpr s
  let i := Clock.I
  let u := Block.part ⬝ Block.part ⬝ Ray.chain 2
  let v := lam (Block.gate ⬝ (var 0 ⬝ i)) ⬝ Ray.chain 1
  let w := Block.gate ⬝ i
  change x ∈ [u,v,w] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact transient (y := Block.point 0) rfl (fixed 0) (by decide)
  · exact transient (y := Block.point 1) rfl (fixed 1) (by decide)
  exact transient (y := Block.point 0) rfl (fixed 0) (by decide)

end FrontierResearch.Phase
