import FrontierResearch.EndSealEqual

/-! The phase adjustment at the end of a lifted path is safe after
excluding the cycles of finitely many periodic targets. -/
namespace FrontierResearch.Ends.Seal
open Beta Tm Strategy Cofinal Protect Block Diagonal
open Tail (G)
open Ray (stage develops)
open Root (Member)
variable {x y u v t a b r m : Tm} {k i j : Nat} {l : List Tm}

theorem phaseMember (a : Member x t) (i) : Member x (stage t i) :=
  let ⟨n,g⟩ := a.2; ⟨tr G a.1 (down G (develops _ _)),n,Phase.shift g i⟩

theorem singleCycle (h : Test x k m) (y : Tm) :
    Most x (fun t => ∀ i, fill k m (stage t i) ≠ y) := by
  by_cases e : ∃ u, Member x u ∧ fill k m u = y
  · obtain ⟨u,a,rfl⟩ := e
    obtain ⟨j,q⟩ := a.2
    refine ⟨(List.range (j+1)).map (stage u),fun t d b p i e => ?_⟩
    have f : stage t i = u := inject h (phaseMember ⟨b,p⟩ _) a e
    obtain ⟨n,g⟩ := p
    obtain ⟨v,w,z⟩ := hit q (i*n)
    apply d
    refine List.mem_map.mpr ⟨v,w,?_⟩
    rw [← z,← f,← Ray.add,Nat.add_comm,← Nat.mul_succ,Phase.back g]
  exact ⟨[],fun _ _ b p i a => e ⟨_,phaseMember ⟨b,p⟩ i,a⟩⟩

theorem outside (h : Test x k m) (l : List Tm) :
    Most x (fun t => ∀ i, fill k m (stage t i) ∉ l) := by
  have a := Almost.all (l := l)
    (P := fun y t => Same G x t → Periodic t → ∀ i, fill k m (stage t i) ≠ y)
    (fun y _ => singleCycle h y)
  exact a.imp fun _ e b p i d => e _ d b p i rfl

theorem infinite (h : Test x k m) (d : Infinite x) : Infinite (fill k m x) := by
  intro l
  obtain ⟨j,v⟩ := outside h l
  obtain ⟨u,a,b,n⟩ := d j
  have q := sendMember h.inert k (show Member x u from ⟨a,b⟩)
  exact ⟨_,q.1,q.2,v _ n a b 0⟩

theorem correct (h : Test x k m) (a : G.Red x u) (b : Member x t)
    (e : fill k m u = fill k m t)
    (d : ∀ i, fill k m (stage t i) ∉ (l.flatMap Ray.targets).map (fill k m)) :
    Avoid l u t := by
  have w (n : Nat) : Avoid l u (stage u n) := by
    induction n with
    | zero => exact .nil _
    | succ n ih =>
      apply ih.trans
      apply (Ray.serialize (par_star (par_refl (stage u n)))).map
      intro v _ q
      refine ⟨q.1,fun j => d (n+1) ?_⟩
      have eq := iter (Or.inl h.inert) k u (n+1)
      rw [e,iter (.inl h.inert)] at eq
      exact List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨_,j,Ray.finite q.2⟩,eq.symm⟩
  obtain ⟨n,f⟩ := agree h a (reaches G b.2.recurs b.1) e
  obtain ⟨i,g⟩ := b.2
  have q := w (n*(i+1))
  rwa [later f (enough n i),Phase.back g] at q

theorem reflect (h : Test x k m) (c : EscapeAt (fill k m x)) : EscapeAt x := by
  intro l
  obtain ⟨y,i,p,a,f,b⟩ := c (l.map (fill k m))
  obtain ⟨s,r,rfl⟩ := preimage h ⟨i,p⟩
  obtain ⟨j,o⟩ := outside h (f ++ (l.flatMap Ray.targets).map (fill k m))
  refine ⟨s,r.1,r.2,fun d => a (List.mem_map.mpr ⟨s,d,rfl⟩),j,fun t n g z => ?_⟩
  have d := o _ n g z
  have q := sendMember h.inert k (show Member x t from ⟨g,z⟩)
  have route := b _ (fun u => d 0 (List.mem_append.mpr (.inl u))) q.1 q.2
  obtain ⟨v,w,e⟩ := liftAvoid h.inert route
  have v0 := (reaches G r.2.recurs r.1).trans (w.map (s := G.Edge) fun _ _ u => u.1)
  exact w.trans (correct h v0 ⟨g,z⟩ e.symm fun i k => d i (List.mem_append.mpr (.inr k)))

end FrontierResearch.Ends.Seal
