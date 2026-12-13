import FrontierResearch.RotorTerm
import FrontierResearch.PhaseResult

/-! Applying a complete development rotates the slots and develops
each payload. A full cycle of successive phases is therefore fixed. -/
namespace FrontierResearch.Rotor
open Beta Tm Ray Block

theorem binder (p n : Nat) (l : List Tm) : ∃ b, build (base p) (n+1) l = lam b := by
  cases l <;> exact ⟨_,rfl⟩

theorem pending (n : Nat) (l : List Tm) (p : Nat) (e : p = n+l.length) :
    star (build (base p) (n+1) l) =
      lam (build (base p) n (l.map (fun x => lift (star x)) ++ [var 0])) := by
  induction l generalizing n with
  | nil =>
    subst p
    exact starBase n
  | cons a l ih =>
    obtain ⟨b,h⟩ := binder p (n+1) l
    have t := ih (n+1) (by simp only [List.length_cons] at e; omega)
    rw [h,star] at t
    rw [build,h,starPushLam,Tm.lam.inj t]
    rfl

theorem rotate (a : Tm) (l : List Tm) (p : Nat) (e : p = l.length) :
    star (build (base p) 0 (a :: l)) =
      build (base p) 0 (l.map star ++ [star a]) := by
  obtain ⟨b,h⟩ := binder p 0 l
  have t := pending 0 l p (by omega)
  rw [h,star] at t
  rw [build,h,push,star,Tm.lam.inj t,beta,buildSub,List.map_append,List.map_map]
  have cancel : subst (betaSub (star a)) ∘ (fun x => lift (star x)) = star := by
    funext x
    simp only [Function.comp,lift,sr]
    exact sid _
  rw [cancel]
  rfl

def mark (x : Tm) := app (var 0) x

def phases (x : Tm) : Nat → List Tm
  | 0 => []
  | j+1 => mark (stage x j) :: phases x j

theorem count (x : Tm) (j : Nat) : (phases x j).length = j := by
  induction j <;> simp_all [phases]

theorem fill (x : Tm) (j : Nat) :
    (phases x j).map star ++ [mark x] = phases x (j+1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [phases,List.map_cons,List.cons_append,ih]
    rfl

def pack (x : Tm) (p : Nat) := build (base p) 0 (phases x (p+1))

theorem fixed {x p} (h : Period x p) : star (pack x p) = pack x p := by
  unfold pack
  rw [phases,rotate _ _ p (count x p).symm]
  change build _ 0 (_ ++ [mark (stage x (p+1))]) = _
  rw [show stage x (p+1) = x from h,fill]
  rfl

end FrontierResearch.Rotor
