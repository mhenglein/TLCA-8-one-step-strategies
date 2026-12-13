import FrontierResearch.RayAccess

/-! Move a common fixed destination along a finite serialization until
the remaining development path avoids both the original and the newly
installed choices. Stop early if a shortcut is already available. -/
namespace FrontierResearch.Ray
open Beta Strategy Cofinal Tail Protect

variable {p q : Table Tm} {x y z u v : Tm} {c n : Nat}

def Exit (x z : Tm) (c : Nat) := ∃ j, c ≤ j ∧ Par z (stage x j)

theorem exitFree (a : Clear p x n) (h : Exit x u n) : Free p u := by
  obtain ⟨j,m,k⟩ := h
  exact fun v r => a j m _ _ r k

def Base (p q : Table Tm) (x y z : Tm) (c : Nat) :=
  Hub p q x y z ∧ G.Red (star x) z ∧ Clear q x c

theorem travel (seg : Segment (stage x n) u v) (o : Clear p x n)
    (b : Base p q x y u c) :
    ∃ k w, Base p k x y w c ∧ (Exit x w c ∨ w = v) := by
  induction seg generalizing q with
  | nil a => exact ⟨q,a,b,.inr rfl⟩
  | @cons a d t e _ ih =>
    by_cases done : Exit x a c
    · exact ⟨q,a,b,.inl done⟩
    have f := exitFree o (show Exit x a n from ⟨n,Nat.le_refl _,e.2⟩)
    obtain ⟨k,l,m⟩ := b.1.push f e.1
    apply ih (q := k)
    refine ⟨l,b.2.1.trans (.one e.1),?_⟩
    intro i h r s a' step
    rcases m _ _ a' with w|⟨rfl,rfl⟩
    · exact b.2.2 i h _ _ w step
    exact done ⟨i,h,step⟩

theorem advance (b : Base p q x y (stage x n) c) (o : Clear p x n) (fuel)
    (h : c ≤ n + fuel) :
    ∃ k w, Base p k x y w c ∧ Exit x w c := by
  induction fuel generalizing q n with
  | zero => exact ⟨q,_,b,n,h,par_refl _⟩
  | succ fuel ih =>
    have t : Clear p x (n+1) := fun i m => o i (by omega)
    have a : Par (stage x n) (stage x (n+1)) := par_star (par_refl _)
    obtain ⟨k,w,d,r|rfl⟩ := travel (serialize a) t b
    · exact ⟨k,w,d,r⟩
    exact ih d t (by omega)

theorem routes (g : Good p) (f : Fresh x) (l : List Tm) :
    ∃ b, ∀ i, b ≤ i → ∀ u ∈ l, Same G x u → Route p u (stage x i) := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons u l ih =>
    obtain ⟨n,k⟩ := ih
    by_cases e : Same G x u
    · obtain ⟨j,m⟩ := allLate g ((invariant e).mp f) (sym G e)
      refine ⟨max n j,fun i h t ht r => ?_⟩
      rcases List.mem_cons.mp ht with rfl|s
      · exact m i (by omega)
      exact k i (by omega) _ s r
    exact ⟨n,fun i h t ht r => k i h _ ((List.mem_cons.mp ht).resolve_left fun a =>
      e (a ▸ r)) r⟩

theorem destination (v : G.Valid p) (g : Good p) (f : Fresh x) (e : Same G x y) :
    ∃ q w c, Base p q x y w c ∧ Exit x w c ∧ w ≠ x := by
  obtain ⟨i,r⟩ := routes g f (x :: y :: p.map Prod.fst)
  obtain ⟨j,h⟩ := clear ((x,x) :: p) f
  let n := i+j+1
  obtain ⟨q,a⟩ := gather v (r n (by unfold n; omega)) e
  obtain ⟨m,d⟩ := clear q f
  have b : Base p q x y (stage x n) (m+j) := by
    refine ⟨a,?_,fun k l => d k (by omega)⟩
    rw [show n = 1+(i+j) by unfold n; omega, add x 1]
    exact develops (star x) _
  have o : Clear p x n :=
    fun t l _ _ k => h t (by unfold n at l; omega) _ _ (List.mem_cons_of_mem _ k)
  obtain ⟨k,w,t,s⟩ := advance b o (m+j) (by omega)
  refine ⟨k,w,_,t,s,?_⟩
  obtain ⟨index,lo,par⟩ := s
  rintro rfl
  exact h index (by omega) _ _ List.mem_cons_self par

end FrontierResearch.Ray
