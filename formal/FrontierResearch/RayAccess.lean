import FrontierResearch.RayOrbit

/-! Every sufficiently late development can reach late developments
on any other orbit in the same nonrepeating class, despite the table. -/
namespace FrontierResearch.Ray
open Beta Strategy Cofinal Protect Tail

variable {x y z : Tm} {p : Table Tm}

def Late (p : Table Tm) (x y : Tm) :=
  ∃ b, ∀ n, b ≤ n → ∃ m, n ≤ m ∧ Route p (stage x n) (stage y m)

theorem Late.trans (a : Late p x y) (b : Late p y z) : Late p x z := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  refine ⟨max i j,fun n h => ?_⟩
  obtain ⟨k,l,r⟩ := u n (by omega)
  obtain ⟨m,t,s⟩ := v k (by omega)
  exact ⟨m,Nat.le_trans l t,r.trans s⟩

theorem bothWays (p : Table Tm) (f : Fresh x) (e : G.Red x y) :
    Late p x y ∧ Late p y x := by
  induction e with
  | nil a =>
    have k : Late p a a := ⟨0,fun i _ => ⟨i,Nat.le_refl _,.nil _⟩⟩
    exact ⟨k,k⟩
  | @cons a b _ m _ ih =>
    have k := step_imp_par (single m)
    obtain ⟨i,u⟩ := clear p f
    obtain ⟨j,v⟩ := clear p (after k f)
    obtain ⟨s,t⟩ := ih (after k f)
    have ab : Late p a b :=
      ⟨j,fun n h => ⟨n,Nat.le_refl _,permitted (tracks k n) (v n h)⟩⟩
    have ba : Late p b a :=
      ⟨i,fun n h => ⟨n+1,Nat.le_succ _,permitted (par_star (tracks k n)) (u (n+1) (by omega))⟩⟩
    exact ⟨ab.trans s,t.trans ba⟩

theorem late (p : Table Tm) (f : Fresh x) (e : Same G x y) : Late p x y := by
  have r := (invariant e).mp f
  obtain ⟨_,s,t⟩ := e
  exact (bothWays p f s).1.trans (bothWays p r t).2

def Demand (p : Table Tm) (x : Tm) := ∀ z ∈ targets x, ∃ i, Route p x (stage z i)
def Good (p : Table Tm) := ∀ e ∈ p, Repeats e.1 ∨ Demand p e.1

theorem jump (g : Good p) (f : Fresh x) (a : Par x y) :
    ∃ n, Route p x (stage y n) := by
  suffices ∀ u v, Fresh u → Segment y u v → v = y → ∃ n, Route p u (stage y n) from
    this x y f (serialize a) rfl
  intro u v t r
  clear f a
  induction r with
  | nil => rintro rfl; exact ⟨0,.nil _⟩
  | @cons b c _ e _ ih =>
    intro eq
    by_cases m : ∃ d, Fixed p b d
    · obtain ⟨d,k⟩ := m
      exact ((g (b,d) k).resolve_left t) y (finite e.2)
    obtain ⟨i,w⟩ := ih (after (step_imp_par (single e.1)) t) eq
    exact ⟨i,.cons ⟨e.1,fun d k => (m ⟨d,k⟩).elim⟩ w⟩

theorem access (g : Good p) (f : Fresh x) (b : Nat) :
    ∃ n, b ≤ n ∧ Route p x (stage x n) := by
  induction b with
  | zero => exact ⟨0,Nat.le_refl _,.nil _⟩
  | succ b ih =>
    obtain ⟨i,r,m⟩ := ih
    obtain ⟨j,s⟩ := jump g ((pathFresh (develops x i)).mp f) (par_star (par_refl _))
    exact ⟨i+1+j,by omega,by rw [add x (i+1)]; exact m.trans s⟩

theorem beyond (c : Clear p x b) {i j} (e : b ≤ i) (h : i ≤ j) :
    Route p (stage x i) (stage x j) := by
  induction h with
  | refl => exact .nil _
  | @step k hk ih =>
    exact ih.trans (permitted (par_star (par_refl _)) (c (k+1) (Nat.le_trans e (Nat.le_succ_of_le hk))))

theorem allLate (g : Good p) (f : Fresh x) (e : Same G x y) :
    ∃ b, ∀ i, b ≤ i → Route p x (stage y i) := by
  obtain ⟨n,r⟩ := late p f e
  obtain ⟨m,c⟩ := clear p ((invariant e).mp f)
  obtain ⟨i,k,s⟩ := access g f (max n m)
  obtain ⟨j,u,v⟩ := r i (by omega)
  exact ⟨j,fun _ h => s.trans (v.trans (beyond c (by omega) h))⟩

end FrontierResearch.Ray
