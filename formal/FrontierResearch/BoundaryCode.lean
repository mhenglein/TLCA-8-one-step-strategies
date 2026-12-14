import FrontierResearch.BoundaryCriterion

/-! The numerical program returns the whole finite image, before any eligibility restriction. -/
namespace FrontierResearch.Boundary
open Beta Tm Cofinal Strategy Protect Block Ends
open Tail (G)
open Ray (stage)
open Context (ClearCycle)
open Sources (Many Pred)
open Ends.Root (Member)
variable {x y z w t s u v : Tm} {n : Nat} {l : List Tm}

open Eff
variable {δ : Type} {a : δ → Nat} {f : δ → Tm} {r q : δ → List Tm}

/-- Applied only to the list of outcomes of an abstraction. -/
def body : Tm → Tm
  | lam b => b
  | t => t

theorem bodyCode (h : C a f) : C a (fun i => body (f i)) := by
  apply h.casesTm
  · intro τ s j hj e
    exact hj.tmVar.congr fun i => by rw [e i]; rfl
  · intro τ s u hu e
    exact hu.congr fun i => by rw [e i]; rfl
  · intro τ s u v hu hv e
    exact (hu.tmApp hv).congr fun i => by rw [e i]; rfl

theorem kept (p : C a r) (b : C a q) :
    C a (fun i => (r i).flatMap fun u => (q i).map (app u)) := by
  apply p.flatMap (g := fun i u => (q i).map (app u))
  apply (b.carry Tm).map (g := fun j => app j.2)
  exact ((C.arg a Tm).carry _).tmApp (C.arg _ _)

theorem fired (p : C a r) (b : C a q) :
    C a (fun i => (r i).flatMap fun u => (q i).map (beta u)) := by
  apply p.flatMap (g := fun i u => (q i).map (beta u))
  apply (b.carry Tm).map (g := fun j => beta j.2)
  exact ((C.arg a Tm).carry _).tmBeta (C.arg _ _)

theorem outcomesCode (h : C a f) : C a (fun i => Peak.outcomes (f i)) := by
  refine C.binder (fun _ _ => Peak.outcomes) ?_ ?_ ?_ (C.const _ 0) h
  · intro τ d s k j _ _ b
    exact b.tmVar.cons (C.const _ [])
  · intro τ d s k u _ _ _ ih
    exact ih.map (g := fun _ => lam) (C.arg d Tm).tmLam
  · intro τ d s k u v _ _ b _ ih jh
    have keep := kept ih jh
    apply b.casesTm
    · intro ρ t j _ e
      exact (keep.reindex t).congr fun i => by rw [e i]; rfl
    · intro ρ t w _ e
      have m := ih.map (g := fun _ => body) (bodyCode (C.arg d Tm))
      have p : C (fun i => d (t i)) (fun i => Peak.outcomes (w i)) := by
        refine (m.reindex t).congr fun i => ?_
        rw [e i]
        simp [Peak.outcomes,List.map_map,Function.comp_def,body]
      exact ((keep.reindex t).append (fired p (jh.reindex t))).congr fun i => by
        rw [e i]; rfl
    · intro ρ t w z _ _ e
      exact (keep.reindex t).congr fun i => by rw [e i]; rfl

theorem imageCode : C (code (α := List Tm)) image :=
  (C.id (List Tm)).flatMap (g := fun _ => Peak.outcomes) (outcomesCode (C.arg _ _))

theorem listOnto (n : Nat) : ∃ l : List Tm, code l = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact ⟨[],rfl⟩
    | succ m =>
      obtain ⟨i,j,e⟩ := TreeCode.pairOnto m
      obtain ⟨u,h⟩ := TreeCode.onto i
      obtain ⟨d,q⟩ := ih j (by have := TreeCode.pairLarge i j; omega)
      refine ⟨u::d,?_⟩
      change TreeCode.pair (TreeCode.encode u) (code d) + 1 = _
      rw [h,q,e]

theorem total : ∃ p : Recursive.Code 1, (∀ n, ∃ v, Recursive.run p (fun _ => n) v) ∧
    ∀ l : List Tm, Recursive.run p (fun _ => code l) (code (image l)) := by
  obtain ⟨p,h⟩ := imageCode
  refine ⟨p,fun n => ?_,h⟩
  obtain ⟨d,rfl⟩ := listOnto n
  exact ⟨_,h d⟩

end FrontierResearch.Boundary
