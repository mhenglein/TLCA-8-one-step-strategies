import FrontierResearch.PeakCost

/-! Mark the constructors which may be consumed in beta reduction.
Marks neither prevent nor create redexes. Renaming leaves them in
place and substitution carries a copy with every copied argument. -/
namespace FrontierResearch.Origin

inductive Term where
  | var (i : Nat)
  | app (label : Nat) (f a : Term)
  | lam (label : Nat) (body : Term)
deriving DecidableEq

open Term
variable {a b u v x y z : Term}

def raw : Term → Beta.Tm
  | var i => .var i
  | app _ f a => .app (raw f) (raw a)
  | lam _ b => .lam (raw b)

def ren (r : Nat → Nat) : Term → Term
  | var i => var (r i)
  | app l f a => app l (ren r f) (ren r a)
  | lam l b => lam l (ren (Beta.under r) b)

def up (σ : Nat → Term) : Nat → Term
  | 0 => var 0
  | i+1 => ren Nat.succ (σ i)

def subst (σ : Nat → Term) : Term → Term
  | var i => σ i
  | app l f a => app l (subst σ f) (subst σ a)
  | lam l b => lam l (subst (up σ) b)

def arg (a : Term) : Nat → Term
  | 0 => a
  | i+1 => var i

def beta (b a) := subst (arg a) b

inductive Parallel : Term → Term → Prop where
  | var (i) : Parallel (.var i) (.var i)
  | app {l f g a b} : Parallel f g → Parallel a b → Parallel (.app l f a) (.app l g b)
  | lam {l b c} : Parallel b c → Parallel (.lam l b) (.lam l c)
  | beta {l k b c a d} : Parallel b c → Parallel a d →
      Parallel (.app l (.lam k b) a) (beta c d)

def dev : Term → Term
  | var i => var i
  | lam l b => lam l (dev b)
  | app _ (lam _ b) a => beta (dev b) (dev a)
  | app l f a => app l (dev f) (dev a)

theorem rawRen (r : Nat → Nat) (t) : raw (ren r t) = Beta.ren r (raw t) := by
  induction t generalizing r with
  | var => rfl
  | app _ _ _ h k => simp [raw,ren,Beta.ren,h,k]
  | lam _ _ h => simp [raw,ren,Beta.ren,h]

theorem rawSub (σ : Nat → Term) (t) :
    raw (subst σ t) = Beta.Tm.subst (fun i => raw (σ i)) (raw t) := by
  induction t generalizing σ with
  | var => rfl
  | app _ _ _ h k => simp [raw,subst,Beta.Tm.subst,h,k]
  | lam _ _ h =>
    simp only [raw,subst,Beta.Tm.subst,h]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ => simp [up,Beta.Tm.up,Beta.shift_eq,rawRen]

theorem rawBeta (b a) : raw (beta b a) = Beta.Tm.beta (raw b) (raw a) := by
  rw [beta,rawSub,Beta.Tm.beta]
  congr 1
  funext i
  cases i <;> rfl

theorem rawDev (t) : raw (dev t) = Beta.star (raw t) := by
  induction t with
  | var => rfl
  | lam _ _ h => simp [dev,raw,Beta.star,h]
  | app _ f _ h k =>
    cases f <;> simp only [raw,dev,Beta.star,rawBeta] at *
    · exact congrArg (Beta.Tm.app _) k
    · exact congr (congrArg Beta.Tm.app h) k
    exact congr (congrArg Beta.Tm.beta (Beta.Tm.lam.inj h)) k

theorem lift {s t} (p : Beta.Par s t) (e : raw x = s) :
    ∃ y, Parallel x y ∧ raw y = t := by
  induction p generalizing x with
  | var =>
    cases x <;> cases e
    exact ⟨_,.var _,rfl⟩
  | lam _ h =>
    cases x <;> cases e
    obtain ⟨b,r,g⟩ := h rfl
    exact ⟨_,.lam r,congrArg _ g⟩
  | app _ _ h k =>
    cases x <;> cases e
    obtain ⟨_,r,g⟩ := h rfl
    obtain ⟨_,s,m⟩ := k rfl
    exact ⟨_,.app r s,congr (congrArg Beta.Tm.app g) m⟩
  | beta _ _ h k =>
    cases x with
    | app l f b =>
      cases f <;> cases e
      obtain ⟨_,r,g⟩ := h rfl
      obtain ⟨_,s,m⟩ := k rfl
      exact ⟨_,.beta r s,by rw [rawBeta,g,m]⟩
    | _ => cases e

end FrontierResearch.Origin
