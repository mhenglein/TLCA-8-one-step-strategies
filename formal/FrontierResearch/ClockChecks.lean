import FrontierResearch.ClockResult

/-! A genuine off-path step, unbounded phase mismatch, an escaping
payload and a class where the dispatcher cannot apply. -/
namespace FrontierResearch.Clock
open Beta Tm Strategy Strict Enumeration Eff Diagonal
local infixl:70 " ⬝ " => Tm.app

def J := lam (var 0 ⬝ (lam (var 0 ⬝ (D ⬝ var 0)) ⬝ var 0)) ⬝ I

theorem inside : Step H J :=
  .appLeft (.lam (.appRight (.appLeft (.root _ _))))

theorem offPath (i) : J ≠ tick i := by
  intro e
  have v : 1 = i := (congrArg read e).trans (recognize i)
  subst i
  exact (by decide : J ≠ H) e

theorem early (p : Engine) (x) : run p (tag J x) = pack (x,3) := by
  rw [atTag p (acceptsAll (.tail (start 1) inside)),onTag,if_neg (offPath _)]
  rfl

theorem mismatch :
    ∃ f, EffectiveStrategy f ∧ Legal f ∧ Catches f ∧
      (∀ i j x y, Converts x y → Intersect f (tag (tick i) x) (tag (tick j) y)) ∧
      (∀ i, Intersect f (tag J B) (tag (tick i) B)) ∧
      Escape.Escapes betaSystem B := by
  obtain ⟨f,e,l,c,m,_⟩ := unbounded
  have t {a b x y} (p : Multi G a) (q : Multi G b) (r : Converts x y) :
      Intersect f (tag a x) (tag b y) := by
    have u := Enumeration.graph.reverse (converted (both p (.refl x)))
    exact m _ _ ⟨x,u⟩ (u.trans ((faithful.mpr r).trans (converted (both q (.refl y)))))
  exact ⟨f,e,l,c,fun i j _ _ => t (start i) (start j),
    fun i => t (.tail (start 1) inside) (start i) (.nil _),StrictExamples.escapesB⟩

theorem strict (b : Nat → Nat → Nat) (hb : Recursive.Binary b) :
    (∃ x, Proper.Hard (radius b) x ∧ Tagged x) ∧
    (∃ y, Proper.Hard (radius b) y ∧ ¬ Tagged y) := by
  obtain ⟨⟨x,_,r⟩,⟨y,_,s,n,_⟩⟩ := far b hb
  exact ⟨⟨_,hard r,into x⟩,⟨y,hard s,n⟩⟩

theorem omegaOutside :
    (¬ Tagged Controls.omega) ∧ ¬ Converts Controls.omega (box Controls.omega) := by
  have n : ¬ Tagged Controls.omega :=
    outside (fun _ r => by
      have same {u} (m : Multi Controls.omega u) : u = Controls.omega := by
        induction m with
        | refl => rfl
        | tail _ s ih =>
          subst_vars
          exact List.mem_singleton.mp (show _ ∈ [Controls.omega] from
            (mem_steps_iff_step _ _).mpr s)
      exact (same r).symm ▸ Multi.refl _)
  exact ⟨n,fun e => n ⟨_,e⟩⟩

end FrontierResearch.Clock
