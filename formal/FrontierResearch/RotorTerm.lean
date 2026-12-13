import FrontierResearch.Triangle

/-! Arrange an arbitrary number of slots in a rotating application.
Indices count from the innermost binder. A list of slots is stored
last first. `push n f a` represents λ x₁ … xₙ. f x₁ … xₙ a. -/
namespace FrontierResearch.Rotor
open Beta Tm

abbrev lift (x : Tm) := ren Nat.succ x

def push : Nat → Tm → Tm → Tm
  | 0, f, a => app f a
  | n+1, f, a => lam (push n (app (lift f) (var 0)) (lift a))

def turn (n : Nat) (f : Tm) :=
  lam (push n (app (lift f) (lift f)) (var 0))

def seed (n : Nat) := lam (turn n (var 0))
def base (n : Nat) := turn n (seed n)

def build (b : Tm) (n : Nat) : List Tm → Tm
  | [] => b
  | a :: l => push n (build b (n+1) l) a

theorem pushSub (σ : Nat → Tm) (n : Nat) (f a : Tm) :
    subst σ (push n f a) = push n (subst σ f) (subst σ a) := by
  induction n generalizing σ f a with
  | zero => rfl
  | succ n ih => simp only [push,subst,ih,lift,sr,up,rs,shift_eq]

theorem turnSub (σ : Nat → Tm) (n : Nat) (f : Tm) :
    subst σ (turn n f) = turn n (subst σ f) := by
  simp only [turn,subst,pushSub,lift,sr,up,rs,shift_eq]

theorem baseSub (σ : Nat → Tm) (n : Nat) : subst σ (base n) = base n := by
  simp only [base,turnSub,seed,subst,up]

theorem buildSub (σ : Nat → Tm) (p n : Nat) (l : List Tm) :
    subst σ (build (base p) n l) = build (base p) n (l.map (subst σ)) := by
  induction l generalizing n with
  | nil => exact baseSub _ _
  | cons a l ih => simp only [build,pushSub,List.map,ih]

theorem starRen (r : Nat → Nat) (x : Tm) : star (ren r x) = ren r (star x) := by
  induction x using star.induct generalizing r with
  | case1 => rfl
  | case2 _ ih => simp only [ren,star,ih]
  | case3 _ _ ih jh => simp only [ren,star,ih,jh,renBeta]
  | case4 f _ h ih jh =>
    have e := congr (congrArg Tm.app (ih r)) (jh r)
    cases f with
    | lam => exact (h _ rfl).elim
    | var | app => exact e

theorem starPushApp (n : Nat) (f x a : Tm) :
    star (push n (app f x) a) = push n (star (app f x)) (star a) := by
  induction n generalizing f x a with
  | zero => rfl
  | succ n ih =>
    rw [push,star,ih,push]
    simp only [lift,starRen]
    exact congrArg (fun t => lam (push n t (ren Nat.succ (star a))))
      (show app (star (lift (app f x))) (var 0) = _ by rw [lift,starRen])

theorem starPushLam (n : Nat) (b a : Tm) :
    star (push (n+1) (lam b) a) = lam (push n (star b) (lift (star a))) := by
  rw [push,star,starPushApp]
  have h : star (app (lift (lam b)) (var 0)) = star b := by
    change beta (star (ren (under Nat.succ) b)) (var 0) = _
    rw [beta,starRen,sr]
    have e : (fun i => betaSub (var 0) (under Nat.succ i)) = Tm.var := by
      funext i; cases i <;> rfl
    rw [e,sid]
  rw [h,lift,starRen]

theorem starSeed (n : Nat) : star (seed n) = seed n := by
  simp only [seed,turn,star,starPushApp,lift,ren]

theorem starBase (n : Nat) :
    star (base n) = lam (push n (base n) (var 0)) := by
  have h : star (app (seed n) (seed n)) = base n := by
    change beta (star (turn n (var 0))) (star (seed n)) = _
    have t := Tm.lam.inj (show lam (star (turn n (var 0))) = seed n from starSeed n)
    rw [t,starSeed,beta,turnSub]
    rfl
  have e : lift (base n) = base n := by
    rw [← sid (base n)]
    rw [lift,rs,baseSub,sid]
  unfold base turn
  rw [star,starPushApp,← show ren Nat.succ (app (seed n) (seed n)) =
    app (lift (seed n)) (lift (seed n)) from rfl,starRen,h]
  rw [show ren Nat.succ (base n) = base n from e]
  rfl

end FrontierResearch.Rotor
