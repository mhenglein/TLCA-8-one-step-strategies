import FrontierResearch.RaySerial

/-! Complete development sends a parallel step to another parallel step.
A repeated orbit forces repetition throughout its conversion class. -/
namespace FrontierResearch.Ray
open Beta Strategy Cofinal Protect Tail
open RedirectCore (iterate_add)

abbrev stage := System.iterate star
def Repeats (x : Tm) := ∃ i j, stage x (i+(j+1)) = stage x i
abbrev Fresh (x : Tm) := ¬ Repeats x
variable {x y : Tm} {p : Table Tm}

theorem add (x i j) : stage x (i+j) = stage (stage x i) j := iterate_add _ _ _ _

theorem tracks (a : Par x y) (n) : Par (stage x n) (stage y n) := by
  induction n with
  | zero => exact a
  | succ _ h => exact par_star (par_star h)

theorem develops (x n) : G.Red x (stage x n) := by
  induction n with
  | zero => exact .nil _
  | succ _ ih => exact ih.trans (G.develops _)

theorem leaves (f : Fresh x) (l : List Tm) :
    ∃ n, ∀ i, n ≤ i → stage x i ∉ l := by
  induction l with
  | nil => exact ⟨0,fun _ _ => List.not_mem_nil⟩
  | cons u l ih =>
    obtain ⟨n,r⟩ := ih
    by_cases a : ∃ j, stage x j = u
    · obtain ⟨j,rfl⟩ := a
      refine ⟨max n (j+1),fun i m v => ?_⟩
      have eq := (List.mem_cons.mp v).resolve_right (r _ (by omega))
      exact f ⟨j,i-j-1,by rw [show j+(i-j-1+1)=i by omega,eq]⟩
    exact ⟨n,fun i m v => a ⟨i,(List.mem_cons.mp v).resolve_right (r _ m)⟩⟩

theorem often (e : Repeats x) : ∃ t, ∀ n, ∃ i, n ≤ i ∧ stage x i = t := by
  obtain ⟨i,j,h⟩ := e
  refine ⟨stage x i,?_⟩
  intro n
  induction n with
  | zero => exact ⟨i,Nat.zero_le _,rfl⟩
  | succ n ih =>
    obtain ⟨k,v,q⟩ := ih
    exact ⟨k+(j+1),by omega,by rw [add,q,← add,h]⟩

theorem before (a : Par x y) (f : Fresh y) : Fresh x := by
  intro e
  obtain ⟨t,h⟩ := often e
  obtain ⟨n,l⟩ := leaves f (targets t)
  obtain ⟨i,b,q⟩ := h n
  exact l _ b (q ▸ finite (tracks a i))

theorem after (a : Par x y) (f : Fresh x) : Fresh y := by
  apply before (par_star a)
  rintro ⟨i,j,e⟩
  exact f ⟨1+i,j,by rw [Nat.add_assoc,add x 1,add x 1]; exact e⟩

theorem pathFresh (a : G.Red x y) : Fresh x ↔ Fresh y := by
  induction a with
  | nil => exact Iff.rfl
  | cons e _ ih =>
    have h := step_imp_par (single e)
    exact Iff.trans ⟨after h,before h⟩ ih

theorem invariant (a : Same G x y) : Fresh x ↔ Fresh y := by
  obtain ⟨_,r,s⟩ := a
  exact (pathFresh r).trans (pathFresh s).symm

def Clear (p : Table Tm) (x : Tm) (n : Nat) :=
  ∀ i, n ≤ i → ∀ u v, Fixed p u v → ¬ Par u (stage x i)

theorem clear (p : Table Tm) (f : Fresh x) : ∃ n, Clear p x n := by
  obtain ⟨n,k⟩ := leaves f (p.flatMap fun e => targets e.1)
  exact ⟨n,fun i h u v m a => k _ h (List.mem_flatMap.mpr ⟨(u,v),m,finite a⟩)⟩

theorem permitted (a : Par x y) (e : ∀ u v, Fixed p u v → ¬ Par u y) : Route p x y :=
  (serialize a).map fun _ _ t => ⟨t.1,fun v m => (e _ v m t.2).elim⟩

end FrontierResearch.Ray
