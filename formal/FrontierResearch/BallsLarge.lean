import FrontierResearch.BallsCenter

/-! Under separation, both families contain arbitrarily large balls of
parallel reduction. All the terms in a chosen ball use the same other child. -/
namespace FrontierResearch.Balls
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open DirectedReturn (Recurrent hereditary)
open Sides (Works Joint Confined catchUp common changeLeft changeRight)
open Ray (stage develops targets)
open Ends.Root (Member left right Box)
open Context (Span ClearCycle spread)
open Component (Family Divided Enclosed First Second Both Hit)
open Origins (Active Round)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v w a b t f g r s : Tm} {n m i j : Nat} {l : List Tm}

/-- Quantify over the radius and finite set before selecting the center.
Parallel reduction is reflexive, so n steps include all shorter spans. -/
def Large (A : Tm → Prop) :=
  ∀ (n : Nat) (d : List Tm), ∃ u, u ∉ d ∧ A u ∧ ∀ y, Span n u y → A y

theorem first (h : Active x l (f ⬝ a))
    (i : Hit (l.map left) f) (j : Hit (l.map right) a) (c : Confined l f a right) :
    Large (First l f a) := by
  intro n d
  obtain ⟨u,v,o,k,b⟩ := center h i j (Box (l.map left ++ d) (l.map right)) n
  have p : v ∈ l.map right := c u v k.leftMatch k.rightMatch k.trip.1
  have miss : u ∉ l.map left ++ d := fun r => o (Root.box r p)
  refine ⟨u,fun r => miss (List.mem_append.mpr (.inr r)),
    ⟨fun r => miss (List.mem_append.mpr (.inl r)),v,k⟩,fun y r => ?_⟩
  obtain ⟨t,z⟩ := b y v (r.left v)
  exact ⟨z.resolve_right (fun e => e p),v,tr G (sym G (down G r.red)) k.leftMatch,
    k.rightMatch,hereditary G k.leftRecurrent r.red,k.rightRecurrent,t⟩

theorem second (h : Active x l (f ⬝ a))
    (i : Hit (l.map left) f) (j : Hit (l.map right) a) (c : Confined l f a left) :
    Large (Second l f a) := by
  intro n d
  obtain ⟨u,v,o,k,b⟩ := center h i j (Box (l.map left) (l.map right ++ d)) n
  have p : u ∈ l.map left := c u v k.leftMatch k.rightMatch k.trip.1
  have miss : v ∉ l.map right ++ d := fun r => o (Root.box p r)
  refine ⟨v,fun r => miss (List.mem_append.mpr (.inr r)),
    ⟨fun r => miss (List.mem_append.mpr (.inl r)),u,k⟩,fun y r => ?_⟩
  obtain ⟨t,z⟩ := b u y (r.right u)
  exact ⟨z.resolve_left (fun e => e p),u,k.leftMatch,
    tr G (sym G (down G r.red)) k.rightMatch,k.leftRecurrent,
    hereditary G k.rightRecurrent r.red,t⟩

def Split (l : List Tm) (f : Tm) :=
  ∃ A B, Family l f A ∧ Family l f B ∧ Large A ∧ Large B ∧
    ∀ u v, A u → B v → (¬ Avoid l u v) ∧ (¬ Avoid l v u)

theorem necessary (h : Active x l (f ⬝ a)) (q : Active x l (g ⬝ b))
    (i : Same G f g) (j : Same G a b) (c : ¬ Joint x l (f ⬝ a) (g ⬝ b)) :
    (Split (l.map left) f ∧ Enclosed (l.map right) a) ∨
    (Split (l.map right) a ∧ Enclosed (l.map left) f) := by
  obtain ⟨d,e⟩ := Component.hits h q i j c
  have u := d.transfer i
  have v := e.transfer j
  rcases Sides.separated h q i j c with ⟨s,t⟩|⟨s,t⟩
  · obtain ⟨p,m⟩ := Component.second h d e s
    have r := (Component.second q u v t).1.transfer (sym G j)
    refine .inr ⟨⟨_,_,p,r,second h d e s,second q u v t,fun _ _ y z => ?_⟩,m⟩
    exact ⟨fun a => c (Component.linkSecond h i y z a),
      fun a => c (Component.linkSecond q (sym G i) z y a).symm⟩
  obtain ⟨p,m⟩ := Component.first h d e s
  have r := (Component.first q u v t).1.transfer (sym G i)
  refine .inl ⟨⟨_,_,p,r,first h d e s,first q u v t,fun _ _ y z => ?_⟩,m⟩
  exact ⟨fun a => c (Component.linkFirst h j y z a),
    fun a => c (Component.linkFirst q (sym G j) z y a).symm⟩

end FrontierResearch.Balls
