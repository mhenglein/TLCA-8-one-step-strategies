import FrontierResearch.SphereList

/-! Reach one entire outer layer. The suffix beyond its last crossing is safe. -/
namespace FrontierResearch.Sphere
open Beta Cofinal Strategy Protect Block Ends
open Tail (G)
open Ray (stage)
open Boundary (image inImage)
variable {x y t u v s : Tm} {n m k : Nat}

def Pass (x : Tm) (k n m : Nat) :=
  layer x k m = [] ∨
    ∃ s ∈ layer x k n, ∀ t ∈ layer x k m, Avoid (region x n) s t

def Request (x : Tm) (k n : Nat) := ∃ m, n < m ∧ Pass x k n m

/-- Keep the start on the inner layer, independent of the outer one. -/
theorem forward (p : Period x k) (h : Infinite x → EscapeAt x) (n : Nat) :
    Request x k n := by
  by_cases g : Infinite x
  · have b : Boundary.Touch x (region x n) :=
      ⟨x,⟨refl G _,k,p⟩,center x (n+1)⟩
    obtain ⟨u,_,_,r,v,c,w⟩ := Ends.choose (h g) _ (Boundary.typical b)
    obtain ⟨l,f⟩ := r.2
    obtain ⟨a,j⟩ := absorb x l
    refine ⟨n+a+1,by omega,.inr ⟨v,(exactLayer p).mpr ⟨c.1,c.out,c.2.1⟩,?_⟩⟩
    intro t i
    obtain ⟨e,o,q⟩ := (exactLayer p).mp i
    have d := reduct e
    exact w.2.2.1.trans (f t (fun z => o (grow (by omega : a ≤ n+a+1) (j t z d))) (down G d) q)
  · have fin : ∃ l : List Tm, ∀ t, Same G x t → Periodic t → t ∈ l := by
      apply Classical.byContradiction
      intro a
      apply g
      intro l
      apply Classical.byContradiction
      intro b
      exact a ⟨l,fun t e q => Classical.byContradiction fun i => b ⟨t,e,q,i⟩⟩
    obtain ⟨l,f⟩ := fin
    obtain ⟨a,j⟩ := absorb x l
    refine ⟨n+a+1,by omega,.inl ?_⟩
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t i
    obtain ⟨e,o,q⟩ := (exactLayer p).mp i
    have d := reduct e
    exact o (grow (by omega : a ≤ n+a+1) (j t (f t (down G d) q) d))

/-- Re-entry is allowed. Each new exit restores the invariant directly. -/
theorem last {P : Tm → Prop} (p : Period x k) (r : Path Phase.Adj u t) (a : u ∈ region x m ∨ P u)
    (b : ∀ v ∈ layer x k m, P v)
    (c : ∀ v w, P v → Par v w → w ∉ region x m → P w) :
    t ∈ region x m ∨ P t := by
  induction r with
  | nil => exact a
  | @cons u v _ e _ ih =>
    apply ih
    by_cases i : v ∈ region x m
    · exact .inl i
    right
    rcases a with j|h
    · exact b v ((exactLayer p).mpr ⟨step.mpr ⟨u,j,e.2.2⟩,i,e.2.1⟩)
    · exact c _ _ h e.2.2 i

theorem witness (p : Period x k) (g : Infinite x) (r : Request x k n) :
    ∃ s ∈ layer x k n, Exit x (region x n) s := by
  obtain ⟨m,h,a|⟨s,i,f⟩⟩ := r
  · obtain ⟨t,e,q,o⟩ := g (region x m)
    have z := last (P := fun _ => False) p (Phase.exactPath ⟨_,p⟩ q e)
      (.inl (center x m)) (by simp [a]) (fun _ _ no => no.elim)
    exact (o (z.resolve_right id)).elim
  refine ⟨s,i,((exactLayer p).mp i).2.1,region x m,fun t o e q => ?_⟩
  have z := last (P := Avoid (region x n) s) p (Phase.exactPath ⟨_,p⟩ q e)
    (.inl (center x m)) f ?_
  · exact z.resolve_left o
  · exact fun _ _ a b c => a.trans (Boundary.serial b (fun j => c (grow h j)))

theorem restrict {l : List Tm} (a : ∀ t ∈ l, G.Red x t → t ∈ region x n)
    (r : G.Red x s) (e : Avoid (region x n) s t) : Avoid l s t := by
  induction e with
  | nil => exact .nil _
  | cons b _ ih =>
    exact .cons ⟨b.1,fun j => b.2 (a _ j r)⟩ (ih (r.trans (.one b.1)))

theorem localTest (p : Period x k) :
    (Infinite x → EscapeAt x) ↔ ∀ n, Request x k n := by
  refine ⟨forward p,fun h g l => ?_⟩
  obtain ⟨n,a⟩ := absorb x l
  obtain ⟨s,i,_,d,f⟩ := witness p g (h n)
  obtain ⟨e,o,q⟩ := (exactLayer p).mp i
  have r := reduct e
  exact ⟨s,down G r,q,fun j => o (a _ j r),d,fun t j b u => restrict a r (f t j b u)⟩

theorem criterion : EscapeCondition ↔ ∀ x k, Period x k → ∀ n, Request x k n := by
  refine ⟨fun h x k p => (localTest p).mp (h x), fun h x g => ?_⟩
  obtain ⟨u,e,⟨k,p⟩,_⟩ := g []
  have i : Infinite u := by
    intro l
    obtain ⟨t,b,q,a⟩ := g l
    exact ⟨t,tr G (sym G e) b,q,a⟩
  intro l
  obtain ⟨s,b,q,o,d,r⟩ := (localTest p).mpr (h u k p) i l
  exact ⟨s,tr G e b,q,o,d,fun t j m => r t j (tr G (sym G e) m)⟩

end FrontierResearch.Sphere
