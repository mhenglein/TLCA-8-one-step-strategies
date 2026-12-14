import FrontierResearch.ComponentFamilies

/-! Separation of two active matches forces directed incomparability outside
one projection in a recurrent component. -/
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

theorem Family.transfer {A : Tm → Prop} (h : Family l f A) (i : Same G f g) :
    Family l g A := by
  refine ⟨fun u p => ?_,h.2⟩
  have k := h.1 u p
  exact ⟨tr G k.1 i,k.2⟩

/-- The two right components can start out different. Match the second
one by recurrence before following the given path on the left. -/
theorem linkFirst (h : Active x l (f ⬝ a)) (j : Same G a b)
    (p : First l f a u) (q : First l g b v) (r : Avoid (l.map left) u v) :
    Joint x l (f ⬝ a) (g ⬝ b) := by
  obtain ⟨e,y,m⟩ := p
  obtain ⟨_,z,k⟩ := q
  have d := reaches G k.rightRecurrent (tr G (tr G m.rightMatch j) (sym G k.rightMatch))
  have t := Root.lift (app · z) Step.appLeft (fun _ i => Root.awayL i _) r
  exact common h (m.trip.1.trans ((changeRight e d).trans (t.trans k.trip.2)))

theorem linkSecond (h : Active x l (f ⬝ a)) (i : Same G f g)
    (p : Second l f a u) (q : Second l g b v) (r : Avoid (l.map right) u v) :
    Joint x l (f ⬝ a) (g ⬝ b) := by
  obtain ⟨e,y,m⟩ := p
  obtain ⟨_,z,k⟩ := q
  have d := reaches G k.leftRecurrent (tr G (tr G m.leftMatch i) (sym G k.leftMatch))
  have t := Root.lift (app z) Step.appRight (fun _ j => Root.awayR j _) r
  exact common h (m.trip.1.trans ((changeLeft e d).trans (t.trans k.trip.2)))

theorem obstruction (h : Active x l (f ⬝ a)) (q : Active x l (g ⬝ b))
    (i : Same G f g) (j : Same G a b) (c : ¬ Joint x l (f ⬝ a) (g ⬝ b)) :
    (Divided (l.map left) f ∧ Enclosed (l.map right) a) ∨
    (Divided (l.map right) a ∧ Enclosed (l.map left) f) := by
  obtain ⟨d,e⟩ := hits h q i j c
  rcases Sides.separated h q i j c with ⟨s,t⟩|⟨s,t⟩
  · obtain ⟨p,m⟩ := second h d e s
    have r := (second q (d.transfer i) (e.transfer j) t).1.transfer (sym G j)
    refine .inr ⟨⟨_,_,p,r,fun _ _ u v => ?_⟩,m⟩
    exact ⟨fun a => c (linkSecond h i u v a),
      fun a => c (linkSecond q (sym G i) v u a).symm⟩
  obtain ⟨p,m⟩ := first h d e s
  have r := (first q (d.transfer i) (e.transfer j) t).1.transfer (sym G i)
  refine .inl ⟨⟨_,_,p,r,fun _ _ u v => ?_⟩,m⟩
  exact ⟨fun a => c (linkFirst h j u v a),
    fun a => c (linkFirst q (sym G j) v u a).symm⟩

end FrontierResearch.Component
