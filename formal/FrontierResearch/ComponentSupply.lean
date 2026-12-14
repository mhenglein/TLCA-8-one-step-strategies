import FrontierResearch.SidesSeparation

/-! A returning match can be chosen below any given pair of matching children,
outside any prescribed finite set. -/
namespace FrontierResearch.Component
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open DirectedReturn (Recurrent hereditary)
open Sides (Works Joint Confined catchUp common changeLeft changeRight)
open Ray (stage develops targets)
open Ends.Root (Member left right Box)
open Context (Span ClearCycle spread)
open Origins (Active Round)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v w a b t f g r s : Tm} {n m i j : Nat} {l : List Tm}

def Returns (l : List Tm) (z u v : Tm) :=
  Avoid l z (u ⬝ v) ∧ Avoid l (u ⬝ v) z

/-- From arbitrary matching children, obtain reducts jointly reachable from the
origin with a safe return. Only the resulting application must miss the extra list. -/
theorem supply (h : Active x l (f ⬝ a)) (i : Same G u f) (j : Same G v a)
    (extra : List Tm) :
    ∃ g b, G.Red u g ∧ G.Red v b ∧ g ⬝ b ∉ extra ∧ Returns l (f ⬝ a) g b := by
  obtain ⟨k,s⟩ := catchUp i
  obtain ⟨m,d⟩ := catchUp j
  obtain ⟨e,c⟩ := Context.clearMost (Sides.excluded (l ++ extra) (k+m))
  obtain ⟨t,y,o,r⟩ := h e
  obtain ⟨g,b,rfl,hf,ha⟩ := Context.parts (r.2.2.1.map fun _ _ p => p.1)
  obtain ⟨p,q,out⟩ := Sides.finish y.2 (c _ o y.2) (Sides.together g b (k+m))
  have weaken {w z} (a : Avoid (l ++ extra) w z) : Avoid l w z :=
    a.map fun _ _ b => ⟨b.1,fun u => b.2 (List.mem_append.mpr (.inl u))⟩
  refine ⟨_,_,s (k+m) (by omega) _ hf,d (k+m) (by omega) _ ha,?_,
    r.toTarget.trans (weaken p),(weaken q).trans r.toOrigin⟩
  intro e
  have a := List.mem_append.mpr (Or.inr (a := _ ∈ l) e)
  exact out.elim (fun k => Root.awayL k _ a) (fun k => Root.awayR k _ a)

def Hit (l : List Tm) (f : Tm) :=
  ∃ u, u ∈ l ∧ Same G f u ∧ Recurrent G u

def Clear (l : List Tm) (u : Tm) := ∀ y, G.Red u y → y ∉ l

theorem Clear.sub (p : Clear l u) (r : G.Red u v) : Clear l v :=
  fun _ s => p _ (r.trans s)

theorem Clear.avoid (p : Clear l u) (r : G.Red u v) : Avoid l u v := by
  induction r with
  | nil => exact .nil _
  | cons e _ ih => exact .cons ⟨e,p _ (.nil _)⟩ (ih (p.sub (.one e)))

/-- If no recurrent reduct lies on a finite list, pass each reachable
listed term once and leave its entire set of predecessors behind. -/
theorem dichotomy (l : List Tm) (f : Tm) :
    Hit l f ∨ ∃ c, G.Red f c ∧ Clear l c := by
  induction l generalizing f with
  | nil => exact .inr ⟨_,.nil _,fun _ _ => List.not_mem_nil⟩
  | cons x l ih =>
    rcases ih f with ⟨u,h,i,j⟩|⟨c,r,k⟩
    · exact .inl ⟨u,.tail _ h,i,j⟩
    by_cases p : G.Red c x
    · by_cases q : Recurrent G x
      · exact .inl ⟨x,.head _,down G (r.trans p),q⟩
      obtain ⟨y,e⟩ := Classical.not_forall.mp q
      obtain ⟨s,t⟩ := Classical.not_imp.mp e
      refine .inr ⟨y,r.trans (p.trans s),fun z v h => ?_⟩
      rcases List.mem_cons.mp h with h|h
      · exact t (h ▸ v)
      exact k _ (p.trans (s.trans v)) h
    refine .inr ⟨c,r,fun z v h => ?_⟩
    rcases List.mem_cons.mp h with h|h
    · exact p (h ▸ v)
    exact k _ v h

end FrontierResearch.Component
