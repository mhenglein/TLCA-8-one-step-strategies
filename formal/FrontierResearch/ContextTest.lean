import FrontierResearch.ContextResidual

/-! Up to first duplication the marker traces the head positions of any filling. A single exposed residual follows every head step of that filling. -/
namespace FrontierResearch.Context
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open LiftHead (Walk)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j : Nat} {l : List Tm}

variable {F J : Tm → Tm}

theorem One.follow (h : One k x F) (a : Tip k x) (e : Head u v) :
    Head (F u) (F v) := by
  induction h with
  | slot _ σ => exact e.sub σ
  | lam => exact False.elim a
  | left _ _ ih => exact .left (ih a)
  | right c _ => rw [Tip] at a; exact False.elim (a.fresh c)

def Looks (F : Tm → Tm) :=
  ∀ {u v}, Head u v → Head (F u) (F v)

theorem followPath (h : Looks F) (r : Path Head u v) :
    Path Head (F u) (F v) := by
  induction r with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (h e) ih

abbrev Protected (n : Nat) := Path (fun x y => Head x y ∧ n ≤ size x)

theorem Protected.tall (r : Protected n x y) (h : Tall n y) : Tall n x := by
  induction r with
  | nil => exact h
  | cons e _ ih =>
    intro z w
    cases w with
    | nil => exact e.2
    | cons j p => cases j.unique e.1; exact ih h _ p

def Trace (F J : Tm → Tm) (m : Nat) :=
  ∀ v, Walk m (F v) (J v) ∧ Protected (size v) (F v) (J v)

theorem test (h : One k x F) (r : Path Head x y) (a : Tip k y) :
    ∃ J m, Trace F J m ∧ (Looks J ∨ Bypass J) := by
  induction r generalizing F with
  | nil => exact ⟨F,0,fun _ => ⟨.nil _,.nil _⟩,.inl (h.follow a)⟩
  | @cons x t y e p ih =>
    obtain ⟨J,g,b⟩ := h.residual e
    cases b with
    | none c => exact (a.fresh (Seal.within c (headRed p))).elim
    | more d =>
      exact ⟨_,1,fun v => ⟨.cons (g v) (.nil _),.one ⟨g v,h.ge v⟩⟩,.inr d⟩
    | one u =>
      obtain ⟨K,m,w,z⟩ := ih u a
      refine ⟨_,m+1,fun v => ?_,z⟩
      obtain ⟨o,d⟩ := w v
      exact ⟨.cons (g v) o,.cons ⟨g v,h.ge v⟩ d⟩

theorem protectedPrefix (q : Trace F J m) (g : Looks J) (p : Tall n (F u))
    (w : Path Head u v) (b : i ≤ n) (s : i ≤ size v) : Tall i (F v) := by
  apply Protected.tall
    (Path.map (q v).2 (fun _ _ e => ⟨e.1,Nat.le_trans s e.2⟩))
  exact fun _ e => Nat.le_trans b (p _ ((q u).1.path.trans ((followPath g w).trans e)))

theorem enlarge (J : Tm → Tm) (k i : Nat) :
    ∃ n, i ≤ n ∧ ∀ x, ClosedAt k x → n ≤ size (J x) → i ≤ size x := by
  obtain ⟨a,r⟩ := limit ((terms k i).map J)
  refine ⟨i+a,Nat.le_add_right _ _,fun x c p => ?_⟩
  by_cases h : size x ≤ i
  · have := r _ (List.mem_map.mpr ⟨x,bounded c h,rfl⟩)
    omega
  omega

end FrontierResearch.Context
