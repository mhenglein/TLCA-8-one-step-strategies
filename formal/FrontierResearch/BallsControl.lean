import FrontierResearch.BallsTower

/-! All paths missing the two bottlenecks preserve the outer eraser. Every
member reaches the deletion in one step, so the families lack full parallel balls. -/
namespace FrontierResearch.Balls
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open DirectedReturn (Recurrent hereditary)
open Sides (Works Joint Confined catchUp common changeLeft changeRight)
open Ray (stage develops targets)
open Ends.Root (Member left right Box)
open Context (Span ClearCycle spread)
open Component (Family Divided Enclosed First Second Both Hit)
open Origins (Active Round)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v w a b t f g r s : Tm} {n m i j : Nat} {l : List Tm}

namespace Tower

theorem outside (i u) : S i u ∉ cut := by
  simp [S,cut,P,E,D]

theorem inside (i) : P i ∈ cut := by cases i <;> simp [cut]

theorem next (i u) (p : Step (S i u) y) : y = P i ∨ ∃ v, y = S i v := by
  cases p with
  | appRight e => exact ((normal i).no e).elim
  | appLeft e =>
    cases e with
    | appRight e => exact ((normal (!i)).no e).elim
    | appLeft e =>
      cases e with
      | root => cases i <;> exact .inl rfl
      | appLeft e => exact ((normal i).no e).elim
      | appRight e => exact .inr ⟨_,rfl⟩

theorem preserve (i) (p : Avoid cut x y) (o : y ∉ cut) (e : ∃ u, x = S i u) :
    ∃ v, y = S i v := by
  induction p with
  | nil => exact e
  | cons h p ih =>
    obtain ⟨u,rfl⟩ := e
    rcases next i u (Ray.single h.1) with rfl|d
    · cases p with
      | nil => exact (o (inside _)).elim
      | cons k => exact (k.2 (inside _)).elim
    exact ih o d

def Towers (i : Bool) (x : Tm) := ∃ n, x = stack i n

theorem family (i) : Family cut (P false) (Towers i) := by
  constructor
  · rintro u ⟨n,rfl⟩
    exact ⟨sym G (down G (base i n)),hereditary G (periodic _).recurs (base i n),outside _ _⟩
  intro l
  obtain ⟨n,h⟩ := Context.limit l
  refine ⟨_,fun b => ?_,n,rfl⟩
  have k (j m) : m ≤ size (payload j m) := by
    induction m generalizing j with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have d := ih (!j)
      simp only [payload,S,size]
      omega
  have c := h _ b
  simp only [stack,S,size] at c
  have d := k i n
  omega

theorem distinct (i) (u v) : S i u ≠ S (!i) v := by
  intro h
  have d := (app.inj h).2
  cases i <;> cases d

theorem blocked (i) (p : Towers i x) (q : Towers (!i) y) : ¬ Avoid cut x y := by
  obtain ⟨n,rfl⟩ := p
  obtain ⟨m,rfl⟩ := q
  intro e
  obtain ⟨v,k⟩ := preserve i e (outside _ _) ⟨_,rfl⟩
  exact distinct i _ _ k.symm

theorem divided : Divided cut (P false) :=
  ⟨_,_,family false,family true,fun _ _ p q => ⟨blocked false p q,blocked true q p⟩⟩

theorem failsOne (i) (p : Towers i x) : ∃ y ∈ cut, Span 1 x y := by
  obtain ⟨n,rfl⟩ := p
  exact ⟨_,inside i,.cons (step_imp_par (erase i _)) (.nil _)⟩

end Tower

end FrontierResearch.Balls
