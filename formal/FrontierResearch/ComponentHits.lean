import FrontierResearch.ComponentSupply

/-! Separation forces both projections to meet recurrent components. A finite set
of reducts alone would not make a term recurrent. -/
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

theorem Hit.transfer (h : Hit l x) (p : Same G x y) : Hit l y := by
  obtain ⟨u,c,i,j⟩ := h
  exact ⟨u,c,tr G (sym G p) i,j⟩

/-- A projection-free cone on either side permits safe passage through
two returning applications, first for the source and then for the target. -/
theorem pass (h : Active x l (f ⬝ a)) (q : Active x l (g ⬝ b))
    (i : Same G f g) (j : Same G a b) (d : G.Red f u) (e : G.Red a v)
    (c : Clear (l.map left) u ∨ Clear (l.map right) v) :
    Joint x l (f ⬝ a) (g ⬝ b) := by
  obtain ⟨r,s,p,t,_,front,_⟩ := supply h (sym G (down G d)) (sym G (down G e)) []
  obtain ⟨y,z,k,m,_,_,back⟩ := supply q
    (tr G (sym G (down G (d.trans p))) i) (tr G (sym G (down G (e.trans t))) j) []
  apply common h
  refine front.trans (Path.trans ?_ back)
  rcases c with c|c
  · exact (changeRight (c _ p) m).trans
      (Root.lift (app · z) Step.appLeft (fun _ w => Root.awayL w _) ((c.sub p).avoid k))
  exact (changeLeft (c _ t) k).trans
    (Root.lift (app y) Step.appRight (fun _ w => Root.awayR w _) ((c.sub t).avoid m))

theorem hits (h : Active x l (f ⬝ a)) (q : Active x l (g ⬝ b))
    (i : Same G f g) (j : Same G a b) (c : ¬ Joint x l (f ⬝ a) (g ⬝ b)) :
    Hit (l.map left) f ∧ Hit (l.map right) a := by
  constructor
  · rcases dichotomy (l.map left) f with p|⟨u,d,r⟩
    · exact p
    exact (c (pass h q i j d (.nil _) (.inl r))).elim
  rcases dichotomy (l.map right) a with p|⟨v,e,s⟩
  · exact p
  exact (c (pass h q i j (.nil _) e (.inr s))).elim

structure Both (l : List Tm) (f a u v : Tm) : Prop where
  leftMatch : Same G u f
  rightMatch : Same G v a
  leftRecurrent : Recurrent G u
  rightRecurrent : Recurrent G v
  trip : Returns l (f ⬝ a) u v

theorem many (h : Active x l (f ⬝ a))
    (i : Hit (l.map left) f) (j : Hit (l.map right) a) (extra : List Tm) :
    ∃ u v, u ⬝ v ∉ extra ∧ Both l f a u v := by
  obtain ⟨r,_,e,p⟩ := i
  obtain ⟨s,_,d,t⟩ := j
  obtain ⟨u,v,m,n,o,k⟩ := supply h (sym G e) (sym G d) extra
  exact ⟨u,v,o,sym G (tr G e (down G m)),sym G (tr G d (down G n)),
    hereditary G p m,hereditary G t n,k⟩

end FrontierResearch.Component
