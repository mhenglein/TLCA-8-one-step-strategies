import FrontierResearch.EndSealRead

/-! An accidental literal marker can only carry transient information.
Develop long enough to erase all such occurrences before comparing
two preimages. -/
namespace FrontierResearch.Ends.Seal
open Beta Tm Strategy Cofinal Protect Block Diagonal
open Tail (G)
open Ray (stage develops)
open Root (Member)
variable {x y u v t a b r m : Tm} {k i j : Nat} {l : List Tm}

/-- Every way to read copies of the marker as the fresh variable
admits a reduction that loses the fresh variable. -/
def Vacant (x : Tm) (k : Nat) (m : Tm) :=
  ∀ w, fill k m w = x → ∃ v, G.Red w v ∧ ClosedAt k v

structure Test (x : Tm) (k : Nat) (m : Tm) : Prop where
  periodic : Periodic x
  scope : ClosedAt (k+1) x
  inert : Inert m
  vacant : Vacant x (k+1) m

theorem ofSize (p : Periodic x) (c : ClosedAt (k+1) x)
    (h : Inert m) (e : size x < size m) : Test x k m := by
  refine ⟨p,c,h,fun w a => ?_⟩
  have d := short h (x := w) (k := k+1) (by rw [a]; exact e)
  exact ⟨w,.nil _,(a.symm.trans d) ▸ c⟩

theorem eventually (p : G.Red x y) : ∃ i, G.Red y (stage x i) := by
  apply p.snocInd (motive := fun t => ∃ i, G.Red t (stage x i)) ⟨0,.nil _⟩
  rintro a b _ ⟨n,r⟩ e
  exact ⟨n+1,G.project a b _ (.inl e) r⟩

theorem within (h : ClosedAt i x) (p : G.Red x u) : ClosedAt i u :=
  (Proper.least _ _).mpr
    (Nat.le_trans (Proper.cheaper (ofPath p)) ((Proper.least _ _).mp h))

theorem forget (h : Test x k m) (p : G.Red x u) :
    ∃ n, stage u n = stage (read m k u) n := by
  let w := read m (k+1) u
  obtain ⟨a,c⟩ := restore h.inert (within h.scope p)
  have r : G.Red (fill (k+1) m w) x := a.symm ▸ h.periodic.recurs _ p
  obtain ⟨t,b,e⟩ := liftPath h.inert r
  obtain ⟨v,q,d⟩ := h.vacant t e.symm
  obtain ⟨n,j⟩ := eventually (b.trans q)
  have z := within d j
  refine ⟨n,?_⟩
  calc
    stage u n = stage (fill (k+1) m w) n := congrArg (stage · n) a.symm
    _ = stage w n := (iter (.inl h.inert) _ _ _).trans (unchanged z _)
    _ = stage (fill (k+1) (var k) w) n :=
      ((iter (.inr ⟨k,rfl⟩) _ _ _).trans (unchanged z _)).symm
    _ = stage (read m k u) n := congrArg (stage · n) (c k)

theorem later (h : stage u i = stage v i) (d : i ≤ j) : stage u j = stage v j := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le d
  rw [Ray.add,Ray.add,h]

theorem agree (h : Test x k m) (a : G.Red x u) (b : G.Red x v)
    (e : fill k m u = fill k m v) : ∃ n, stage u n = stage v n := by
  have q := (decode h.inert u k).symm.trans
    ((congrArg (read m k) e).trans (decode h.inert v k))
  obtain ⟨i,g⟩ := forget h a
  obtain ⟨j,f⟩ := forget h b
  rw [q] at g
  exact ⟨max i j,(later g (Nat.le_max_left _ _)).trans (later f (Nat.le_max_right _ _)).symm⟩

theorem enough (n k : Nat) : n ≤ n*(k+1) := by rw [Nat.mul_succ]; omega

theorem inject (h : Test x k m) (a : Member x u) (b : Member x v)
    (e : fill k m u = fill k m v) : u = v := by
  obtain ⟨n,w⟩ := agree h (reaches G a.2.recurs a.1) (reaches G b.2.recurs b.1) e
  obtain ⟨i,f⟩ := a.2
  obtain ⟨j,g⟩ := b.2
  have q := later w (Nat.le_trans (enough n j) (enough _ i))
  rw [Phase.back f,Nat.mul_right_comm,Phase.back g] at q
  exact q

theorem sendMember (h : Inert m) (k) (a : Member x t) :
    Member (fill k m x) (fill k m t) := by
  have e := reaches G a.2.recurs a.1
  obtain ⟨n,w⟩ := a.2
  exact ⟨down G (forward _ _ e),n,(iter (.inl h) _ _ _).trans (congrArg (fill k m) w)⟩

theorem preimage (h : Test x k m) (a : Member (fill k m x) t) :
    ∃ u, Member x u ∧ t = fill k m u := by
  obtain ⟨u,r,rfl⟩ := liftPath h.inert (reaches G a.2.recurs a.1)
  obtain ⟨n,d⟩ := Phase.eventual (transfer (down G r) h.periodic.repeats)
  obtain ⟨i,z⟩ := a.2
  exact ⟨_,⟨down G (r.trans (develops _ _)),d _ (enough n i)⟩,
    (Phase.back z n).symm.trans (iter (.inl h.inert) _ _ _)⟩

end FrontierResearch.Ends.Seal
