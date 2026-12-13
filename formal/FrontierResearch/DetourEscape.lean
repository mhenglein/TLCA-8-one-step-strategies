import FrontierResearch.DetourGraph
import FrontierResearch.LiftHeadControls

/-! To avoid a finite list, change only the height at the two ends.
At a fresh height every contraction of the argument is safe. -/
namespace FrontierResearch.Detour
open Beta Tm Strategy Cofinal Protect Block Ends
open Tail (G)
open Count (W L)
open Diagonal (size)
open Ray (stage)
local infixl:70 " ⬝ " => Tm.app
variable {n m : Nat} {a b t u v : Tm} {l : List Tm}

theorem infinite : Infinite (L ⬝ a) ↔ Infinite a := by
  constructor
  · intro h l
    obtain ⟨t,s,p,k⟩ := h (l.map (app L))
    obtain ⟨b,rfl,u,q⟩ := member.mp ⟨s,p⟩
    exact ⟨b,u,q,fun m => k (List.mem_map.mpr ⟨b,m,rfl⟩)⟩
  intro h l
  obtain ⟨t,s,p,k⟩ := h (l.map Root.right)
  have g := member.mpr ⟨_,rfl,s,p⟩
  exact ⟨_,g.1,g.2,Root.awayR k L⟩

theorem high (l : List Tm) : ∃ n, layer (n+1) ∉ l := by
  have u : ∃ k, ∀ i, k ≤ i → layer (i+1) ∉ l := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons t l ih =>
      obtain ⟨k,h⟩ := ih
      refine ⟨k+size t,fun i m e => ?_⟩
      have f := congrArg size ((List.mem_cons.mp e).resolve_right (h i (by omega)))
      rw [height] at f
      omega
  obtain ⟨k,f⟩ := u
  exact ⟨k,f k (Nat.le_refl _)⟩

theorem stretch (h : a ∉ l.map Root.right) (n) :
    Avoid l (L ⬝ a) (layer (n+1) ⬝ a) ∧ Avoid l (layer (n+1) ⬝ a) (L ⬝ a) := by
  induction n with
  | zero => exact ⟨.nil _,.nil _⟩
  | succ n ih =>
    exact ⟨ih.1.trans (.one ⟨Ray.edge (.appLeft (taller _)),Root.awayR h _⟩),
      .cons ⟨Ray.edge (lower _ _),Root.awayR h _⟩ ih.2⟩

theorem route (r : G.Red a b) (h : a ∉ l.map Root.right) (k : b ∉ l.map Root.right) :
    Avoid l (L ⬝ a) (L ⬝ b) := by
  obtain ⟨n,j⟩ := high (l.map Root.left)
  have m : Avoid [] a b := r.map fun _ _ e => ⟨e,List.not_mem_nil⟩
  exact (stretch h n).1.trans
    ((Root.lift (app _) Step.appRight (fun _ _ => Root.awayL j _) m).trans (stretch k n).2)

theorem escapeAt (h : Infinite (L ⬝ a)) : EscapeAt (L ⬝ a) := by
  intro l
  obtain ⟨b,s,p,j⟩ := infinite.mp h (l.map Root.right)
  have g := member.mpr ⟨b,rfl,s,p⟩
  refine ⟨_,g.1,g.2,Root.awayR j _,(l.map Root.right).map (app L),?_⟩
  intro t k u v
  obtain ⟨c,rfl,e,q⟩ := member.mp ⟨u,v⟩
  exact route (reaches G q.recurs (tr G (sym G s) e)) j
    (fun m => k (List.mem_map.mpr ⟨_,m,rfl⟩))

theorem family : let t := L ⬝ Block.point 0
    Infinite t ∧ Count.Wide t ∧ ¬ Count.Drifts t ∧ EscapeAt t :=
  ⟨LiftHead.families.1,Count.wide.2.2,Count.cycle _,escapeAt LiftHead.families.1⟩

theorem outside (a : Tm) (n : Nat) : ¬ Periodic (layer (n+2) ⬝ a) := by
  intro h
  have := (periodic.mp h).1
  omega

end FrontierResearch.Detour
