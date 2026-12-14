import FrontierResearch.AnchorFinite
import FrontierResearch.EndRoot

/-! A positive exact-list test for the periodic terms of one class.
The finite ball may include more than the parallel endpoints. -/
namespace FrontierResearch.Names
open Beta Tm Strategy Cofinal Protect Block Eff Anchors
open Tail (G dev)
open Ray (stage targets develops)
open Ends (Infinite EscapeAt)
open Ends.Root (Member Stable)

variable {x y z u v t g f b : Tm} {A : Tm → Prop} {l m : List Tm} {i j : Nat}

def Row (l : List Tm) (t : Tm) :=
  Periodic t ∧ star t ∈ l ∧ (∀ u ∈ l, G.Red t u) ∧
    ∀ v ∈ targets t, ∃ j, stage v j ∈ l

def Certificate (l : List Tm) := ∀ t ∈ l, Row l t

theorem exactList (c : Certificate l) (m : x ∈ l) :
    ∀ t, t ∈ l ↔ Member x t := by
  have closed : ClosedList l :=
    ⟨fun u i => (c u i).2.1,fun u i v p => (c u i).2.2.2 v (Ray.finite p)⟩
  exact fun t => ⟨fun h => ⟨down G ((c x m).2.2.1 _ h),(c t h).1⟩,
    fun a => exhaustive closed m a.1 a.2⟩

theorem existsList (p : Periodic x) (f : ¬ Infinite x) :
    ∃ l, x ∈ l ∧ Certificate l := by
  classical
  obtain ⟨s,j⟩ := Ends.Root.small f
  let l := s.filter fun t => decide (Member x t)
  have e (t) : t ∈ l ↔ Member x t := by
    simp only [l,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun a => ⟨j t a,a⟩⟩
  refine ⟨l,(e _).mpr ⟨refl G _,p⟩,fun t m => ?_⟩
  obtain ⟨i,k,r⟩ := (e _).mp m
  have d : Periodic t := ⟨k,r⟩
  refine ⟨d,(e _).mpr ⟨tr G i (down G (G.develops t)),k,Phase.shift r 1⟩,?_,?_⟩
  · intro u b
    obtain ⟨j,a⟩ := (e _).mp b
    exact reaches G a.recurs (tr G (sym G i) j)
  intro v b
  have o := down G (red G b)
  obtain ⟨n,g⟩ := Phase.eventual (transfer o d.repeats)
  exact ⟨n,(e _).mpr ⟨tr G (tr G i o) (down G (develops _ n)),g n (Nat.le_refl _)⟩⟩

def rowTest (l : List Tm) (t : Tm) : Probe (Row l t) :=
  (periodTest t).both ((Probe.check (star t ∈ l)).both
    ((Probe.every (p := G.Red t) l fun u => paths syntaxCover G.Edge t u).both
      (Probe.every (p := fun v => ∃ j, stage v j ∈ l) (targets t) fun v =>
        Probe.someOf (p := fun j => stage v j ∈ l) Covered.naturals fun j =>
          Probe.check (stage v j ∈ l))))

def test (l : List Tm) : Probe (Certificate l) :=
  Probe.every (p := Row l) l (rowTest l)

variable {δ : Type} {a n : δ → Nat} {w : δ → Tm} {s : δ → List Tm}

theorem rowCode (hs : C a s) (hw : C a w) (hn : C a n) :
    C a (fun i => (rowTest (s i) (w i)).test (n i)) := by
  have r := hs.all (g := fun i u => (paths syntaxCover G.Edge (w i) u).test (n i))
    (reachCode dev Covered.termsCover (hw.carry _) (C.arg a Tm) (hn.carry _))
  have j := (Covered.nums (hn.carry Tm)).any (g := fun i k => decide (stage i.2 k ∈ s i.1))
    ((C.orbit syntaxOps.star ((C.arg a Tm).carry _) (C.arg _ Nat)).memL
      ((hs.carry Tm).carry _))
  have b := (ballCode G dev hw hw.tmSize).all (g := fun i v =>
    (Covered.naturals.atDepth (n i)).any fun k => decide (stage v k ∈ s i)) j
  exact (periodCode hw hn).and ((hw.develop.memL hs).and (r.and b))

theorem testCode (hs : C a s) (hn : C a n) :
    C a (fun i => (test (s i)).test (n i)) := by
  apply hs.all (g := fun i t => (rowTest (s i) t).test (n i))
  exact rowCode (hs.carry _) (C.arg a Tm) (hn.carry _)

end FrontierResearch.Names
