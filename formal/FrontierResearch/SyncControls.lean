import FrontierResearch.SyncFamily

/-! A compatible infinite reverse history can occur inside the recurrent component. Only a single term in this history is periodic. -/
namespace FrontierResearch.Sync
open Beta Tm Strategy Cofinal Protect Block Ends
open Tail (G)
open Ray (stage)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j : Nat} {l : List Tm}

open Clock (I)
open Ray (chain shrink count)
open Count Diagonal DirectedReturn

def wrap : Nat → Tm
  | 0 => base 0
  | n+1 => I ⬝ wrap n

theorem reverseStep (n) : Par (wrap n) (wrap (n+1)) := by
  induction n with
  | zero => exact par_star (par_refl _)
  | succ _ ih => exact .app (par_refl _) ih

theorem wrapped (n) : star (wrap n) = wrap 1 := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

theorem different (n m) (e : wrap n = wrap m) : n = m := by
  have h (i) : size (wrap i) = size (base 0) + 3*i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [wrap,size,ih,show size I = 2 by rfl]; omega
  have j := congrArg size e
  rw [h,h] at j
  omega

theorem recurring (n) : Recurrent G (wrap n) := by
  have a : G.Red (base 0) (wrap n) := by
    induction n with
    | zero => exact .nil _
    | succ i ih => exact ih.trans (toPath (par_imp_multi (reverseStep i)))
  intro y b
  exact (recurrentBase _ (a.trans b)).trans a

/-- Projecting the head step through the displayed internal step
drops one outer identity on each side. The residual parallel step
is given by reverseStep at the preceding index. -/
theorem history (n) :
    Recurrent G (wrap n) ∧ Head (wrap (n+1)) (wrap n) ∧
    Inside (wrap (n+1)) (wrap (n+2)) ∧ Par (wrap n) (wrap (n+1)) ∧
    Near 0 (wrap n) (base 0) ∧ (Periodic (wrap n) ↔ n = 1) := by
  refine ⟨recurring n,.root _ _,.app (.lam (par_refl _)) (reverseStep n),
    reverseStep n,⟨1,1,?_⟩,?_,?_⟩
  · change Context.Span 0 (star (wrap n)) (wrap 1)
    rw [wrapped]
    exact .nil _
  · exact fun p => Classical.byContradiction fun h =>
      Phase.transient (wrapped n) (wrapped 1) (fun e => h (different _ _ e)) p
  · rintro rfl
    exact ⟨0,wrapped _⟩

/-- Applying a substituted variable can spoil the intermediate
equality, even if the whole test eventually returns a variable. -/
def probe := (lam (lam (var 1)) ⬝ var 0) ⬝ (var 0 ⬝ var 0)

theorem erased :
    G.Red probe (var 0) ∧
    star (subst (fun _ => I) probe) ≠ subst (fun _ => I) (star probe) ∧
    stage (subst (fun _ => I) probe) 2 = I := by
  refine ⟨?_,by decide,rfl⟩
  exact .cons (Ray.edge (.appLeft (.root _ _))) (.one (Ray.edge (.root _ _)))

end FrontierResearch.Sync
