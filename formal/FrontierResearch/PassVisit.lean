import FrontierResearch.PassProject

/-! A head step using the free marker can be lost once. A second such loss requires an intervening passage that survives. -/
namespace FrontierResearch.Passage
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b c f g t : Tm} {n m k i j o : Nat}
open Diagonal
variable {S T : Nat → Prop} {σ τ : Nat → Tm}

def Once (k : Nat) (x : Tm) := ∃ F, One k x F

def Linear (o : Nat) (x : Tm) := ∀ y, G.Red x y → Once o y

theorem Linear.tail (h : Linear o x) (p : G.Red x y) : Linear o y :=
  fun _ e => h _ (p.trans e)

theorem Once.parts (c : Once k (f ⬝ a)) :
    (Once k f ∧ ClosedAt k a) ∨ (ClosedAt k f ∧ Once k a) := by
  obtain ⟨_,p⟩ := c
  cases p with
  | left e h => exact .inl ⟨⟨_,e⟩,h⟩
  | right h e => exact .inr ⟨h,_,e⟩

theorem Sweep.forget (p : Sweep S x y) : Sweep Free x y :=
  p.change fun _ h => False.elim h

theorem Sweep.protect (p : Sweep S x y) (a : ClosedAt o x) : Sweep (Watch o) x y :=
  p.scoped a fun _ h e => False.elim (Nat.ne_of_lt h e)

/-- Either this visit survives or the residuals after it can no
longer contract a redex taking the bare variable as argument. -/
theorem checkpoint (r : Visit o x) (h : Once o x) (e : Head x u) (p : Sweep S x y) :
    (Visit o y ∧ ∃ v, Head y v ∧ Sweep Free u v) ∨ (¬ S o ∧ Sweep (Watch o) u y) := by
  induction r generalizing u y with
  | root =>
    cases e with
    | left m => cases m
    | root =>
      have cl := h.parts.resolve_left fun q => Nat.lt_irrefl o q.2
      cases p with
      | app b a =>
        cases a
        cases b with
        | lam z =>
          have g : Sweep (add False Free) _ _ := z.change (by
            intro i v
            cases i <;> exact False.elim v)
          exact .inl ⟨.root _,_,.root _ _,g.fireAt (.var _) (fun _ _ v => v)⟩
      | fire d b a =>
        cases a
        have g : Sweep (add True (Watch o)) _ _ := b.scoped (k := o+1) cl.1 (by
          intro i l t
          cases i with
          | zero => exact True.intro
          | succ i => exact False.elim (Nat.ne_of_lt (Nat.lt_of_succ_lt_succ l) t))
        exact .inr ⟨d _ rfl,g.fireAt (.var _) (fun _ _ _ => True.intro)⟩
  | left w ih =>
    obtain ⟨g,c⟩ := h.parts.resolve_right fun q => w.openTerm q.1
    cases e with
    | root => cases w
    | left e =>
      cases p with
      | fire => cases w
      | app f a =>
        rcases ih g e f with ⟨v,_,d,n⟩|⟨s,t⟩
        · exact .inl ⟨.left v,_,.left d,.app n a.forget⟩
        · exact .inr ⟨s,.app t (a.protect c)⟩

end FrontierResearch.Passage
