import FrontierResearch.MarkerSmall

/-! Lift a single ordinary contraction of the test term, even below a binder. Before the first loss or duplication every reduct retains the size of the inserted term. -/
namespace FrontierResearch.Trap
open Beta Tm Cofinal Strategy Protect Block Ends Count Context Passage
open Diagonal (size ClosedAt Closed)
open Tail (G)
open Ray (stage develops targets)
open Marker
variable {l : List Tm} {F J : Tm → Tm} {r h : Nat} {s : Tm}
open Seal (fill put binder unchanged)
open Root (Member)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b f g t : Tm} {k i j n m o : Nat}

theorem residual (p : One k x F) (e : Step x y) :
    ∃ K, (∀ v, Step (F v) (K v)) ∧ Result k y K := by
  induction e generalizing k F with
  | root b a =>
    obtain ⟨K,g,r⟩ := p.residual (.root b a)
    exact ⟨K,fun v => (g v).step,r⟩
  | appLeft e ih =>
    cases p with
    | left a c =>
      obtain ⟨K,g,r⟩ := ih a
      exact ⟨_,fun v => .appLeft (g v),r.app (.none c)⟩
    | right c a =>
      exact ⟨_,fun _ => .appLeft e,.one (.right (Seal.within c (.one (Ray.edge e))) a)⟩
  | appRight e ih =>
    cases p with
    | left a c =>
      exact ⟨_,fun _ => .appRight e,.one (.left a (Seal.within c (.one (Ray.edge e))))⟩
    | right c a =>
      obtain ⟨K,g,r⟩ := ih a
      exact ⟨_,fun v => .appRight (g v),Result.app (.none c) r⟩
  | lam e ih =>
    cases p with
    | lam a =>
      obtain ⟨K,g,r⟩ := ih a
      exact ⟨_,fun v => .lam (g v),r.lam⟩

theorem outside (p : One k x F) (u : Tm) : size x ≤ size (F u) := by
  induction p with
  | slot => exact positive _
  | lam _ ih => exact Nat.succ_le_succ ih
  | left _ _ ih | right _ _ ih => simp only [size]; omega

theorem through (p : One k x F) (r : G.Red u v) : High (size x) (F u) (F v) := by
  induction r with
  | nil => exact .nil _
  | cons e _ ih => exact .cons ⟨Ray.edge (p.step (Ray.single e)),outside p _⟩ ih

def Trail (F J : Tm → Tm) (n : Nat) :=
  ∀ u, Span n (F u) (J u) ∧ High (size u) (F u) (J u)

theorem next (p : One k x J) (r : Trail F J n) (e : Step x y) :
    ∃ K, Trail F K (n+1) ∧ Result k y K := by
  obtain ⟨K,f,q⟩ := residual p e
  refine ⟨K,fun a => ?_,q⟩
  obtain ⟨b,g⟩ := r a
  exact ⟨by rw [Nat.add_comm]; exact b.trans (.cons (step_imp_par (f a)) (.nil _)),
    g.trans (.one ⟨Ray.edge (f a),p.ge a⟩)⟩

end FrontierResearch.Trap
