import FrontierResearch.EndProgram

/-! If no phase contracts the root, every periodic point in the
class has the same outer constructor. An application then has
two independent periodic components. -/
namespace FrontierResearch.Ends.Root
open Beta Tm Strategy Cofinal Protect Block
open Tail (G)
open Ray (stage develops)
variable {x y f g a b t u v : Tm} {l m : List Tm} {i j : Nat}

def Member (x t : Tm) := Same G x t ∧ Periodic t

def Stable (x : Tm) := ∀ b, ¬ G.Red x (lam b)

theorem Stable.after (s : Stable f) (h : G.Red f g) : Stable g :=
  fun b e => s b (h.trans e)

theorem splitApp (s : Stable f) (r : G.Red (app f a) t) :
    ∃ g b, t = app g b ∧ G.Red f g ∧ G.Red a b := by
  apply r.snocInd (motive := fun z => ∃ g b, z = app g b ∧ G.Red f g ∧ G.Red a b)
    ⟨f,a,rfl,.nil _,.nil _⟩
  rintro _ _ _ ⟨g,b,rfl,h,k⟩ e
  cases Ray.single e with
  | root => exact (s _ h).elim
  | appLeft j => exact ⟨_,_,rfl,h.trans (.one (Ray.edge j)),k⟩
  | appRight j => exact ⟨_,_,rfl,h,k.trans (.one (Ray.edge j))⟩

theorem appDevelop (s : Stable f) (a : Tm) (n : Nat) :
    stage (app f a) n = app (stage f n) (stage a n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change star (stage (app f a) n) = app (star (stage f n)) (star (stage a n))
    rw [ih]
    cases e : stage f n with
    | lam b => exact (s b (e ▸ develops f n)).elim
    | var | app => rfl

theorem pair (s : Stable f) (h : Member f g) (k : Member a b) :
    Member (app f a) (app g b) := by
  have u := reaches G h.2.recurs h.1
  have v := reaches G k.2.recurs k.1
  refine ⟨down G (toPath (.app (ofPath u) (ofPath v))),?_⟩
  obtain ⟨i,r⟩ := h.2
  obtain ⟨j,m⟩ := k.2
  refine ⟨(i+1)*(j+1)-1,?_⟩
  have pos : 0 < (i+1)*(j+1) := Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
  unfold Period
  rw [Nat.sub_add_cancel (by omega),appDevelop (s.after u),Phase.back m,Nat.mul_comm,Phase.back r]

theorem unpair (s : Stable f) (h : Member (app f a) t) :
    ∃ g b, t = app g b ∧ Member f g ∧ Member a b := by
  obtain ⟨g,b,rfl,u,v⟩ := splitApp s (reaches G h.2.recurs h.1)
  obtain ⟨n,r⟩ := h.2
  unfold Period at r
  rw [appDevelop (s.after u)] at r
  have d := Tm.app.inj r
  exact ⟨g,b,rfl,⟨down G u,n,d.1⟩,down G v,n,d.2⟩

theorem lamDevelop (x : Tm) (n : Nat) : stage (lam x) n = lam (stage x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change star (stage (lam x) n) = lam (star (stage x n))
    rw [ih]
    rfl

theorem wrap (h : Member x t) : Member (lam x) (lam t) := by
  have r := reaches G h.2.recurs h.1
  obtain ⟨n,b⟩ := h.2
  exact ⟨down G (toPath (.lam (ofPath r))),n,by unfold Period at *; rw [lamDevelop,b]⟩

theorem unwrap (h : Member (lam x) t) : ∃ y, t = lam y ∧ Member x y := by
  obtain ⟨y,rfl,r⟩ := Diagonal.unLam (ofPath (reaches G h.2.recurs h.1))
  obtain ⟨n,b⟩ := h.2
  unfold Period at b
  rw [lamDevelop] at b
  exact ⟨y,rfl,down G (toPath r),n,Tm.lam.inj b⟩

end FrontierResearch.Ends.Root
