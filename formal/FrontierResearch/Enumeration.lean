import FrontierResearch.Diagonal
import FrontierResearch.Chains

/-! The enumeration successor on full lambda terms. -/
namespace FrontierResearch.Enumeration
open Beta Tm Strategy Cofinal Chains Diagonal

def code (x : Tm) : {n // Codes n x} :=
  Probe.seek Graph.nums (fun n =>
    (Probe.check (decode n = x)).both (.check (size x < n))) (hasCode x)

def rank (x : Tm) := (code x).val

theorem rank_inj {x y} (e : rank x = rank y) : x = y :=
  (code x).property.1.symm.trans ((congrArg decode e).trans (code y).property.1)

def Change (x y : Tm) := Step x y ∨ Step y x

def graph : Graph Tm where
  edge := Change
  symm := Or.symm
  rank := rank
  inj := rank_inj

instance : DecidableRel graph.edge := fun x y =>
  decidable_of_iff (y ∈ steps x ∨ x ∈ steps y)
    (or_congr (mem_steps_iff_step x y) (mem_steps_iff_step y x))

theorem renamed {x y} (h : Step x y) (r : Nat → Nat) : Step (ren r x) (ren r y) := by
  induction h generalizing r with
  | root => rw [renBeta]; exact .root _ _
  | lam _ ih => exact .lam (ih _)
  | appLeft _ ih => exact .appLeft (ih _)
  | appRight _ ih => exact .appRight (ih _)

def pad : Nat → Tm
  | 0 => lam (var 0)
  | n+1 => lam (pad n)

def wrap (n : Nat) (x : Tm) := app (lam (ren Nat.succ x)) (pad n)

theorem wide (n : Nat) (x : Tm) : n < graph.rank (wrap n x) := by
  have sz : n ≤ size (pad n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_succ ih
  apply Nat.lt_of_le_of_lt _ (code (wrap n x)).property.2
  change n ≤ size (lam (ren Nat.succ x)) + size (pad n) + 1
  omega

theorem unwrap (n : Nat) (x : Tm) : Step (wrap n x) x := by
  have eq : beta (ren Nat.succ x) (pad n) = x := by
    rw [beta,sr]
    exact sid x
  exact (congrArg (Step (wrap n x)) eq).mp (Step.root _ _)

theorem wrapped (n : Nat) {x y} (e : graph.edge x y) : graph.edge (wrap n x) (wrap n y) := by
  rcases e with e | e
  · exact .inl (.appLeft (.lam (renamed e _)))
  · exact .inr (.appLeft (.lam (renamed e _)))

theorem room : graph.Room where
  neighbor x k := ⟨_,.inr (unwrap k x),wide k x⟩
  bridge x y k p := by
    apply graph.prepend (.inr (unwrap k x)) (wide k x)
    induction p with
    | nil => exact .last (.inl (unwrap k _))
    | cons e _ ih => exact graph.prepend (wrapped k e) (wide k _) ih

def E : Tm → Tm := graph.E syntaxCover room

theorem oneStep (x : Tm) : Step x (E x) ∨ Step (E x) x := graph.edgeE syntaxCover room x

theorem converted {x y : Tm} (p : Multi x y) : Path graph.edge x y := by
  induction p with
  | refl => exact .nil _
  | tail _ e ih => exact ih.trans (.one (.inl e))

theorem joined {x y : Tm} (p : Path graph.edge x y) : Join x y := by
  induction p with
  | nil => exact ⟨_,.refl _,.refl _⟩
  | @cons u v w e _ ih =>
    obtain ⟨z,vz,wz⟩ := ih
    rcases e with e | e
    · exact ⟨z,Strategy.trans (.tail (.refl _) e) vz,wz⟩
    · obtain ⟨t,ut,zt⟩ := betaSystem.join (u := v) (x := u) (y := z)
        (toPath (.tail (.refl _) e)) (toPath vz)
      exact ⟨t,ofPath ut,Strategy.trans wz (ofPath zt)⟩

theorem enumerates (x : Tm) :
    ∃ s, Path graph.edge x s ∧ ∀ y, Path graph.edge x y → ∃ n, System.iterate E s n = y :=
  graph.enumerates syntaxCover room x

theorem byJoin (x : Tm) :
    ∃ s, Join x s ∧ ∀ y, Join x y → ∃ n, System.iterate E s n = y := by
  obtain ⟨s,xs,h⟩ := enumerates x
  refine ⟨s,joined xs,?_⟩
  rintro y ⟨z,xz,yz⟩
  exact h y ((converted xz).trans (graph.reverse (converted yz)))

end FrontierResearch.Enumeration
