/-! Full contextual beta and parallel contraction on untyped de Bruijn syntax.
Indices past the enclosing binders represent free variables. -/

namespace FrontierResearch.Beta

inductive Tm where
  | var : Nat → Tm
  | app : Tm → Tm → Tm
  | lam : Tm → Tm
deriving DecidableEq, Repr

namespace Tm

/- The usual de Bruijn shift, with an explicit cutoff. -/
def shiftAt (d cut : Nat) : Tm → Tm
  | .var n => if cut ≤ n then .var (n + d) else .var n
  | .app f a => .app (shiftAt d cut f) (shiftAt d cut a)
  | .lam b => .lam (shiftAt d (cut + 1) b)

def shift (d : Nat) (t : Tm) : Tm := shiftAt d 0 t

/- A substitution under one binder. -/
def up (σ : Nat → Tm) : Nat → Tm
  | 0 => .var 0
  | n + 1 => shift 1 (σ n)

/- Parallel capture-avoiding substitution. -/
def subst (σ : Nat → Tm) : Tm → Tm
  | .var n => σ n
  | .app f a => .app (subst σ f) (subst σ a)
  | .lam b => .lam (subst (up σ) b)

def betaSub (a : Tm) : Nat → Tm
  | 0 => a
  | n + 1 => .var n

def beta (b a : Tm) : Tm := subst (betaSub a) b

end Tm

open Tm

inductive Step : Tm → Tm → Prop where
  | root (b a : Tm) : Step (.app (.lam b) a) (beta b a)
  | appLeft {f f' a : Tm} : Step f f' → Step (.app f a) (.app f' a)
  | appRight {f a a' : Tm} : Step a a' → Step (.app f a) (.app f a')
  | lam {b b' : Tm} : Step b b' → Step (.lam b) (.lam b')

inductive Par : Tm → Tm → Prop where
  | var (n : Nat) : Par (.var n) (.var n)
  | app {f f' a a' : Tm} : Par f f' → Par a a' → Par (.app f a) (.app f' a')
  | lam {b b' : Tm} : Par b b' → Par (.lam b) (.lam b')
  | beta {b b' a a' : Tm} :
      Par b b' → Par a a' →
      Par (.app (.lam b) a) (beta b' a')

inductive Multi : Tm → Tm → Prop where
  | refl (t : Tm) : Multi t t
  | tail {a b c : Tm} : Multi a b → Step b c → Multi a c

def star : Tm → Tm
  | .var n => .var n
  | .lam b => .lam (star b)
  | .app (.lam b) a => beta (star b) (star a)
  | .app f a => .app (star f) (star a)

def rootSteps : Tm → Tm → List Tm
  | .lam b, a => [beta b a]
  | _, _ => []

def steps : Tm → List Tm
  | .var _ => []
  | .lam b => (steps b).map Tm.lam
  | .app f a => rootSteps f a ++ (steps f).map (.app · a) ++ (steps a).map (.app f ·)

theorem mem_steps_iff_step (x y : Tm) : y ∈ steps x ↔ Step x y := by
  induction x generalizing y with
  | var n => simp [steps]; intro h; cases h
  | lam b ih =>
    simp only [steps,List.mem_map,ih]
    constructor
    · rintro ⟨_,h,rfl⟩; exact .lam h
    · intro h; cases h with | lam e => exact ⟨_,e,rfl⟩
  | app f a ih jh =>
    simp only [steps,List.mem_append,List.mem_map,ih,jh]
    constructor
    · rintro ((r | ⟨_,e,rfl⟩) | ⟨_,e,rfl⟩)
      · cases f <;> simp [rootSteps] at r
        subst y
        exact .root _ _
      · exact .appLeft e
      · exact .appRight e
    · intro h
      cases h with
      | root => exact .inl (.inl List.mem_cons_self)
      | appLeft e => exact .inl (.inr ⟨_,e,rfl⟩)
      | appRight e => exact .inr ⟨_,e,rfl⟩

theorem par_refl (x : Tm) : Par x x := by
  induction x with
  | var => exact .var _
  | app _ _ ih jh => exact .app ih jh
  | lam _ ih => exact .lam ih

theorem step_imp_par {x y : Tm} (h : Step x y) : Par x y := by
  induction h with
  | root => exact .beta (par_refl _) (par_refl _)
  | appLeft _ ih => exact .app ih (par_refl _)
  | appRight _ ih => exact .app (par_refl _) ih
  | lam _ ih => exact .lam ih

namespace Multi

theorem lam {b b'} (h : Multi b b') : Multi (.lam b) (.lam b') := by
  induction h with
  | refl => exact .refl _
  | tail _ e ih => exact .tail ih (.lam e)

theorem app {f f' a a'} (h : Multi f f') (k : Multi a a') :
    Multi (.app f a) (.app f' a') := by
  induction k with
  | refl =>
    induction h with
    | refl => exact .refl _
    | tail _ e ih => exact .tail ih (.appLeft e)
  | tail _ e ih => exact .tail ih (.appRight e)

end Multi

theorem par_imp_multi {x y : Tm} (h : Par x y) : Multi x y := by
  induction h with
  | var => exact .refl _
  | app _ _ ih jh => exact ih.app jh
  | lam _ ih => exact ih.lam
  | beta _ _ ih jh => exact .tail (ih.lam.app jh) (.root _ _)

end FrontierResearch.Beta
