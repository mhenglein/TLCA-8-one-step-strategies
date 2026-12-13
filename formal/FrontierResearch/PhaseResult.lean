import FrontierResearch.PhaseSearch

/-! Each given radius yields a single program. The cycle count
specialization works without knowing the lengths of the cycles. -/
namespace FrontierResearch.Phase
open Beta Strategy Cofinal Protect Tail Block
open Ray (Repeats stage develops)
variable {u v x y z : Tm} {k n : Nat}
open Strict Enumeration Eff

def Miss (r : Radius) (x : Tm) :=
  ∃ u v k l, Multi x u ∧ Multi x v ∧ Period u k ∧ Period v l ∧
    ∀ j, stage v j ∉ wave u (r u v k l)

theorem uniform {r : Radius} (c : Computed r) :
    ∃ f, EffectiveStrategy f ∧ Legal f ∧ (∀ t, Proper.Acts f t) ∧ Catches f ∧
      ∀ x y, Converts x y → Intersect f x y ∨ (Miss r x ∧ ¬ Clock.Tagged x) := by
  obtain ⟨f,h,t,m,k,j⟩ := Block.uniform (detector c) (covers r)
  refine ⟨f,h,t,m,k,fun x y e => (j _ _ e).imp_right ?_⟩
  rintro ⟨⟨u,v,a,b,_,_,i,l,p,q,z⟩,g⟩
  exact ⟨⟨u,v,i,l,ofPath a,ofPath b,p,q,fun j r =>
    Bool.noConfusion (((succeeds q).mpr ⟨j,r⟩).symm.trans z)⟩,g⟩

theorem cycles (n : Nat) :
    ∃ f, EffectiveStrategy f ∧ Legal f ∧ (∀ t, Proper.Acts f t) ∧ Catches f ∧
      ∀ x y, Converts x y → (CycleBound n x ∨ Clock.Tagged x) → Intersect f x y := by
  have c : Computed (fun _ _ _ _ => n) := fun _ _ _ _ => C.const _ n
  obtain ⟨f,h,t,m,k,j⟩ := uniform (r := fun _ _ _ _ => n) c
  refine ⟨f,h,t,m,k,fun x y e g => (j _ _ e).resolve_right ?_⟩
  rintro ⟨⟨u,v,i,l,a,b,p,q,z⟩,r⟩
  obtain ⟨w,s⟩ := distance (g.resolve_right r) (down G (toPath a)) (down G (toPath b))
    ⟨i,p⟩ ⟨l,q⟩
  exact z w s.member

theorem fresh (a : ¬ Repeats x) : CycleBound n x := by
  refine ⟨[],Nat.zero_le _,fun t h e => ?_⟩
  exact (a (transfer (sym G h) e.repeats)).elim

theorem finite (a : FiniteCore x) : ∃ n, CycleBound n x := by
  obtain ⟨l,h⟩ := a
  exact ⟨l.length,l,Nat.le_succ _,fun t e p => ⟨t,(h t).mpr ⟨e,p⟩,0,rfl⟩⟩

/-- The same untagged class defeats every constant radius,
even on ordered pairs with the least possible period. -/
theorem failure (n) :
    ∃ i, Multi (Block.point 0) (Block.point i) ∧
      ∀ j, stage (Block.point i) j ∉ wave (Block.point 0) n := by
  let l := wave (Block.point 0) n
  have miss : ∃ i, Block.point i ∉ l := by
    apply Classical.byContradiction
    intro h
    obtain ⟨i,j,a,_,e⟩ := collision l Block.point fun i _ =>
      Classical.byContradiction fun m => h ⟨i,m⟩
    exact Nat.ne_of_lt a (distinct e)
  obtain ⟨i,s⟩ := miss
  have p : Period (Block.point i) 0 := fixed i
  have r := recurrent p _ (toPath (infiniteCore.2 i).2)
  refine ⟨i,ofPath r,fun j m => s ?_⟩
  have e := back p j
  rw [Nat.mul_one] at e
  rwa [e] at m

theorem unbounded (n) :
    Miss (fun _ _ _ _ => n) (Block.point 0) ∧ ¬ Clock.Tagged (Block.point 0) := by
  obtain ⟨i,h,s⟩ := failure n
  exact ⟨⟨_,_,0,0,.refl _,h,fixed 0,fixed i,s⟩,possible.2⟩

theorem noPeriodsOnly (r : Nat → Nat → Nat) : ¬ Complete (fun _ _ => r) := by
  intro c
  obtain ⟨i,h,s⟩ := failure (r 0 0)
  obtain ⟨j,m⟩ := c _ _ 0 0 (fixed 0) (fixed i) (down G (toPath h))
  exact s j m.member

end FrontierResearch.Phase
