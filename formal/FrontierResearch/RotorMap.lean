import FrontierResearch.RotorCode

/-! Congruence of the rotation and faithful closure by a shared
prefix of lambdas. The prefix also covers open input terms. -/
namespace FrontierResearch.Rotor
open Beta Tm Strategy Enumeration Proper Diagonal Ray Block

variable {x y u v : Tm} {k : Nat}

theorem liftPath (h : Multi x y) : Multi (lift x) (lift y) := by
  induction h with
  | refl => exact .refl _
  | tail _ e ih => exact .tail ih (renamed e _)

theorem pushPath (n : Nat) (h : Multi x y) (g : Multi u v) :
    Multi (push n x u) (push n y v) := by
  induction n generalizing x y u v with
  | zero => exact h.app g
  | succ n ih => exact (ih ((liftPath h).app (.refl _)) (liftPath g)).lam

theorem pushConv (n : Nat) (h : Converts x y) (g : Converts u v) :
    Converts (push n x u) (push n y v) := by
  obtain ⟨_,a,b⟩ := joined h
  obtain ⟨_,c,d⟩ := joined g
  exact joinConversion ⟨_,pushPath n a c,pushPath n b d⟩

theorem preserve (p : Nat) (h : Converts x y) : Converts (pack x p) (pack y p) := by
  suffices ∀ j k, Converts (build (base p) k (phases x j)) (build (base p) k (phases y j))
    from this (p+1) 0
  intro j k
  induction j generalizing k with
  | zero => exact .nil _
  | succ j ih =>
    apply pushConv k (ih (k+1))
    obtain ⟨_,r,s⟩ := joined (((graph.reverse (converted (ofPath (develops x j)))).trans
      h).trans (converted (ofPath (develops y j))))
    exact joinConversion ⟨_,(.refl (var 0) : Multi _ _).app r,(Multi.refl _).app s⟩

theorem closeConv (n : Nat) : Converts (closeN x n) (closeN y n) ↔ Converts x y := by
  constructor
  · intro e
    obtain ⟨_,r,s⟩ := joined e
    obtain ⟨u,rfl,h⟩ := lowerPath r
    exact joinConversion ⟨u,h,lower s⟩
  intro e
  obtain ⟨_,r,s⟩ := joined e
  exact joinConversion ⟨_,Proper.liftPath n r,Proper.liftPath n s⟩

theorem closePeriod (n : Nat) (h : Period x k) : Period (closeN x n) k := by
  have e (i : Nat) : stage (closeN x n) i = closeN (stage x i) n := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change star (stage (closeN x n) i) = closeN (star (stage x i)) n
      rw [ih]
      clear ih
      induction n with
      | zero => rfl
      | succ _ g => exact congrArg lam g
  exact (e (k+1)).trans (congrArg (fun t => closeN t n) h)

theorem scope {n : Nat} (h : need x ≤ n) : Closed (closeN x n) := by
  have e (k j : Nat) : ClosedAt j (closeN x k) ↔ ClosedAt (j+k) x := by
    induction k generalizing j with
    | zero => exact Iff.rfl
    | succ k ih =>
      change ClosedAt (j+1) (closeN x k) ↔ _
      rw [ih,show j+1+k=j+(k+1) by omega]
  exact (e n 0).mpr ((least _ _).mpr (by omega))

end FrontierResearch.Rotor
