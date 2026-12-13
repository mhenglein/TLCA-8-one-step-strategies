import FrontierResearch.OriginMarks

/-! Every ordinary reduct can carry the same surviving marks.
Mutual reachability therefore gives an invariant. -/
namespace FrontierResearch.Origin
open Term
variable {a b u v x y z : Term}

open Phase Block

theorem self (x : Term) : Parallel x x := by
  induction x with
  | var => exact .var _
  | lam _ _ h => exact .lam h
  | app _ _ _ h k => exact .app h k

theorem fewer (x : Term) {i j} (l : i ≤ j) : marks (run x j) ⊆ marks (run x i) := by
  induction l with
  | refl => exact List.Subset.refl _
  | step _ h => exact (decrease (triangle (self _))).trans h

theorem rawRun (x i) : raw (run x i) = Ray.stage (raw x) i := by
  induction i with
  | zero => rfl
  | succ _ h => exact (rawDev _).trans (congrArg Beta.star h)

def Uses (l : List Nat) (x : Term) := ∀ m ∈ marks x, m.2 ∈ l

variable {s t : Beta.Tm} {l : List Nat} {L : List Mark}

theorem Uses.sub (h : Uses l x) (m : marks y ⊆ marks x) : Uses l y :=
  fun _ a => h _ (m a)

def Survives (x : Term) (L : List Mark) := ∀ i, L ⊆ marks (run x i)

theorem stable (e : Parallel x y) : Survives x L ↔ Survives y L :=
  ⟨fun a i => (a (i+1)).trans (sandwich e i).1,fun a i => (a i).trans (sandwich e i).2⟩

def Keeps (l : List Nat) (L : List Mark) (s : Beta.Tm) :=
  ∃ x, raw x = s ∧ Uses l x ∧ Survives x L

theorem carry (h : Keeps l L s) (p : Beta.Par s t) : Keeps l L t := by
  obtain ⟨x,r,m,u⟩ := h
  obtain ⟨y,e,n⟩ := lift p r
  exact ⟨y,n,m.sub (decrease e),(stable e).mp u⟩

theorem down (h : Keeps l L s) (p : Beta.Multi s t) : Keeps l L t := by
  induction p with
  | refl => exact h
  | tail _ e ih => exact carry ih (Beta.step_imp_par e)

theorem invariant (c : Converts s t) (p : DirectedBeta.RecurrentTerm s)
    (q : DirectedBeta.RecurrentTerm t) : Keeps l L s ↔ Keeps l L t := by
  obtain ⟨u,a,b⟩ := Enumeration.joined c
  exact ⟨fun h => down (down h a) (q _ b),fun h => down (down h b) (p _ a)⟩

theorem periodic (c : Converts s t) (p : Periodic s) (q : Periodic t) :
    Keeps l L s ↔ Keeps l L t :=
  invariant c ((DirectedBeta.recurrent _).mpr p.recurs) ((DirectedBeta.recurrent _).mpr q.recurs)

end FrontierResearch.Origin
