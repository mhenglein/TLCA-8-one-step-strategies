import FrontierResearch.SyntaxCode
import FrontierResearch.RecursiveCompiler

/-! An effective confluent abstract system with no recursive one-step
Church--Rosser strategy.  The blocks are indexed by lambda terms.  A
block has two origins, two returning arms on each side, and two-way
bridges whose port is selected by a bounded beta probe.  The diagonal term
chooses the bridge opposite to the ports selected by any proposed recursive
strategy. -/
namespace FrontierResearch.Barrier

open Beta Tm Diagonal Enumeration Strategy Cofinal
open Eff Recursive

abbrev Vertex := Bool × (Tm × Option (Bool × Nat))

def origin (s : Bool) (t : Tm) : Vertex := (s,(t,none))
def arm (s b : Bool) (t : Tm) (k : Nat) : Vertex := (s,(t,some (b,k)))

def descendants : Nat → Tm → List Tm
  | 0, t => [t]
  | k+1, t =>
      let l := descendants k t
      l ++ l.flatMap steps

def probe (t : Tm) := app t (numeral (TreeCode.encode t))

def hasTag (t : Tm) (k n : Nat) : Bool :=
  (descendants k (probe t)).any (fun u => u = numeral n)

def tag (b c : Bool) : Nat := (if b then 2 else 0) + (if c then 1 else 0)

def next (v : Vertex) : List Vertex :=
  let s := v.1
  let t := v.2.1
  match v.2.2 with
  | none => [arm s false t 0,arm s true t 0]
  | some (b,k) =>
      let base := [origin s t,arm s b t (k+1)]
      if s then base ++
          (if hasTag t k (tag false b) then [arm false false t k] else []) ++
          (if hasTag t k (tag true b) then [arm false true t k] else []) else
        base ++
          (if hasTag t k (tag b false) then [arm true false t k] else []) ++
          (if hasTag t k (tag b true) then [arm true true t k] else [])

def Edge (x y : Vertex) := y ∈ next x

def Conv (x y : Vertex) := Edge x y ∨ Edge y x

def Multi : Vertex → Vertex → Prop := Path Edge

abbrev iterate := @System.iterate Vertex

def Legal (f : Vertex → Vertex) :=
  ∀ x, ((next x = [] ∧ f x = x) ∨ Edge x (f x))

def CR (f : Vertex → Vertex) :=
  ∀ x y, Path Conv x y → ∃ m n, iterate f x m = iterate f y n

namespace Graph

@[simp] theorem next_origin (s : Bool) (t : Tm) :
    next (origin s t) = [arm s false t 0,arm s true t 0] := by
  rfl

@[simp] theorem next_arm (s b : Bool) (t : Tm) (k : Nat) :
    next (arm s b t k) =
      if s then [origin s t,arm s b t (k+1)] ++
          (if hasTag t k (tag false b) then [arm false false t k] else []) ++
          (if hasTag t k (tag true b) then [arm false true t k] else []) else
        [origin s t,arm s b t (k+1)] ++
          (if hasTag t k (tag b false) then [arm true false t k] else []) ++
          (if hasTag t k (tag b true) then [arm true true t k] else []) := by
  rfl

theorem origin_edge (s b : Bool) (t : Tm) :
    Edge (origin s t) (arm s b t 0) := by
  cases s <;> cases b <;> simp [Edge,origin,arm,next]

theorem return_edge (s b : Bool) (t : Tm) (k : Nat) :
    Edge (arm s b t k) (origin s t) := by
  cases s <;> cases b <;> simp [Edge,origin,arm,next]

theorem forward_edge (s b : Bool) (t : Tm) (k : Nat) :
    Edge (arm s b t k) (arm s b t (k+1)) := by
  cases s <;> cases b <;> simp [Edge,origin,arm,next]

theorem bridge_edge {t : Tm} {b c : Bool} {k : Nat}
    (h : hasTag t k (tag b c) = true) :
    Edge (arm false b t k) (arm true c t k) := by
  cases b <;> cases c <;> simp [tag,Edge,origin,arm,next] at h ⊢
  all_goals exact h

theorem bridge_back_edge {t : Tm} {b c : Bool} {k : Nat}
    (h : hasTag t k (tag b c) = true) :
    Edge (arm true c t k) (arm false b t k) := by
  cases b <;> cases c <;> simp [tag,Edge,origin,arm,next] at h ⊢
  all_goals exact h

theorem origin_arm_path (s b : Bool) (t : Tm) : ∀ k,
    Path Edge (origin s t) (arm s b t k)
  | 0 => .one (origin_edge s b t)
  | k+1 => Path.trans (origin_arm_path s b t k)
      (.one (forward_edge s b t k))

theorem back_edge {x y : Vertex} (h : Edge x y) : Path Edge y x := by
  rcases x with ⟨s,⟨t,o⟩⟩
  cases o with
  | none =>
    simp [Edge,next,arm] at h
    rcases h with h | h
    · subst y; exact .one (return_edge s false t 0)
    · subst y; exact .one (return_edge s true t 0)
  | some p =>
    rcases p with ⟨b,k⟩
    cases s with
    | false =>
      simp [Edge,next,arm] at h
      rcases h with h | h
      · subst y; exact origin_arm_path false b t k
      · rcases h with h | h
        · subst y
          exact Path.trans (.one (return_edge false b t (k+1)))
            (origin_arm_path false b t k)
        · rcases h with h | h
          · rcases h with ⟨h,hy⟩
            subst y; exact .one (bridge_back_edge h)
          · rcases h with ⟨h,hy⟩
            subst y; exact .one (bridge_back_edge h)
    | true =>
      simp [Edge,next,arm] at h
      rcases h with h | h
      · subst y; exact origin_arm_path true b t k
      · rcases h with h | h
        · subst y
          exact Path.trans (.one (return_edge true b t (k+1)))
            (origin_arm_path true b t k)
        · rcases h with h | h
          · rcases h with ⟨h,hy⟩
            subst y; exact .one (bridge_edge h)
          · rcases h with ⟨h,hy⟩
            subst y; exact .one (bridge_edge h)

end Graph

def graphSystem : Cofinal.System Vertex where
  next := next
  dev := id
  develops := by intro x; exact .nil x
  project := by
    intro x y w h p
    rcases h with h | h
    · exact Path.trans (Graph.back_edge h) p
    · subst y
      exact p

theorem neverNormal (v : Vertex) : next v ≠ [] := by
  rcases v with ⟨s,t,_|⟨b,k⟩⟩
  · simp [next]
  · cases s <;> simp [next]

theorem reverse {x y : Vertex} (r : Path Edge x y) : Path Edge y x := by
  induction r with
  | nil => exact .nil _
  | cons h _ ih => exact ih.trans (Graph.back_edge h)

theorem confluent {x y : Vertex} (r : Path Conv x y) : Path Edge y x := by
  induction r with
  | nil => exact .nil _
  | cons h _ ih => exact ih.trans (h.elim Graph.back_edge Path.one)

end FrontierResearch.Barrier
