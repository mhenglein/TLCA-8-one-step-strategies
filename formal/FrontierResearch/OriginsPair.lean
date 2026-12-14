import FrontierResearch.OriginsActive

/-! Only two origins need be reached at once. Enlarge the deletion
by the old exceptions before invoking the pair hypothesis. -/
namespace FrontierResearch.Origins
open Beta Tm Cofinal Strategy Protect Block Ends Count
open Tail (G)
open Ray (stage develops targets)
open Root (Member)
open LiftHead (Walk Shadow Watched)
open Context (ClearCycle)
variable {x y z u v w a b t f g : Tm} {n m k i j : Nat} {l d : List Tm}

def Pair (x : Tm) :=
  ∀ d z w, Active x d z → Active x d w →
    ∃ t, Member x t ∧ t ∉ d ∧ Avoid d t z ∧ Avoid d t w

theorem required (h : EscapeAt x) : Pair x := by
  intro d z w p q
  obtain ⟨t,e,a,i,b⟩ := h d
  exact ⟨t,⟨e,a⟩,i,p.hit b,q.hit b⟩

/-- A common start in the pair test can be exceptional for the
old deletion. Test two refined origins outside the old exceptions. -/
theorem combine (c : Caught x) (h : Pair x) (p : Active x d z) (q : Active x d w) :
    ∃ v, Active x d v ∧ Avoid d v z ∧ Avoid d v w := by
  obtain ⟨_,l,b⟩ := activeCover c d
  obtain ⟨u,o,r⟩ := p.refine c l
  obtain ⟨u',o',r'⟩ := q.refine c l
  obtain ⟨t,m,i,a,j⟩ := h _ _ _ o o'
  obtain ⟨v,_,g,s⟩ := b t (fun e => i (List.mem_append.mpr (.inr e))) m.1 m.2
  exact ⟨v,g,s.toTarget.trans ((relax a).trans r),s.toTarget.trans ((relax j).trans r')⟩

theorem list (c : Caught x) (h : Pair x) (p : Active x d z) (s : List Tm) :
    ∃ v, Active x d v ∧ ∀ u ∈ s, Active x d u → Avoid d v u := by
  induction s with
  | nil => exact ⟨z,p,by simp⟩
  | cons u s ih =>
    obtain ⟨v,a,b⟩ := ih
    by_cases q : Active x d u
    · obtain ⟨y,g,k,r⟩ := combine c h a q
      refine ⟨y,g,fun w i e => ?_⟩
      rcases List.mem_cons.mp i with rfl|j
      · exact r
      exact k.trans (b w j e)
    refine ⟨v,a,fun w i e => b w ?_ e⟩
    exact (List.mem_cons.mp i).resolve_left (fun j => q (j ▸ e))

theorem escape (a : Infinite x) (c : Caught x) (h : Pair x) : EscapeAt x := by
  intro d
  obtain ⟨z,p⟩ := any c a d
  obtain ⟨s,l,b⟩ := activeCover c d
  obtain ⟨v,g,r⟩ := list c h p s
  obtain ⟨t,e,i,f⟩ := g.from
  refine ⟨t,e.1,e.2,i,l,fun u j m o => ?_⟩
  obtain ⟨w,k,q,y⟩ := b _ j m o
  exact (f.trans (r _ k q)).trans y.toTarget

theorem localTest (a : Infinite x) (c : Caught x) : EscapeAt x ↔ Pair x :=
  ⟨required,escape a c⟩

open Diagonal (Closed)
local infixl:70 " ⬝ " => Tm.app

def Test := ∀ b a, Closed (lam b ⬝ a) → Periodic (lam b ⬝ a) →
  Infinite (lam b ⬝ a) → (∃ l, Traps (lam b ⬝ a) l) → Pair (lam b ⬝ a)

theorem criterion : EscapeCondition ↔ Test := by
  refine ⟨fun e _ _ _ _ h _ => required (e _ h),fun t => Trap.criterion.mpr ?_⟩
  rintro b a c p h ⟨l,r⟩
  exact escape h r.caught (t _ _ c p h ⟨l,r⟩)

theorem sufficient (p : Test) : ProtectBeta.Goal := Ends.sufficient (criterion.mpr p)

end FrontierResearch.Origins
