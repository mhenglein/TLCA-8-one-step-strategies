import FrontierResearch.NamesLift

/-! One common stage suffices at every leaf of the finite syntax tree. -/
namespace FrontierResearch.Names
open Beta Tm Strategy Cofinal Protect Block Eff Anchors
open Tail (G dev)
open Ray (stage targets develops)
open Ends (Infinite EscapeAt)
open Ends.Root (Member Stable)

variable {x y z u v t g f b : Tm} {A : Tm → Prop} {l m : List Tm} {i j : Nat}

variable (d : Recognizer A)

def accept : Tm → Nat → Bool
  | var _, _ => true
  | lam t, k => accept t k
  | app f u, k =>
    if isLam f then (d.check (app f u)).test k else accept f k && accept u k

theorem sound (t : Tm) (k) (h : accept d t k = true) : Named A t := by
  induction t with
  | var i => exact .atom _
  | lam t ih => exact .binder (ih h)
  | app f u ih jh =>
    cases b : isLam f with
    | true =>
      simp only [accept,b,if_true] at h
      exact .redex _ ((d.check _).sound k h)
    | false =>
      simp only [accept,b,Bool.false_eq_true,if_false,Bool.and_eq_true] at h
      exact .product b (ih h.1) (jh h.2)

theorem full (a : Roots A) (h : Named A t) : ∃ i, ∀ j, i ≤ j → accept d t j = true := by
  induction h with
  | redex t m =>
    obtain ⟨b,v,rfl⟩ := rootShape (a _ m).2
    exact (d.check _).full m
  | atom => exact ⟨0,fun _ _ => rfl⟩
  | binder _ ih => exact ih
  | product b _ _ ih jh =>
    obtain ⟨i,e⟩ := ih
    obtain ⟨k,f⟩ := jh
    exact ⟨i+k,fun j p => by simp [accept,b,e j (by omega),f j (by omega)]⟩

variable {δ : Type} {a n : δ → Nat} {w : δ → Tm}

theorem lamCode (h : C a w) : C a (fun i => isLam (w i)) := by
  apply h.casesTm
  · intro τ r j _ e
    exact (C.const _ false).congr fun i => by rw [e]; rfl
  · intro τ r y _ e
    exact (C.const _ true).congr fun i => by rw [e]; rfl
  intro τ r u v _ _ e
  exact (C.const _ false).congr fun i => by rw [e]; rfl

theorem acceptCode (hw : C a w) (hn : C a n) :
    C a (fun i => accept d (w i) (n i)) := by
  refine C.binder (fun i _ t => accept d t (n i)) ?_ ?_ ?_ (C.const _ 0) hw
  · intro τ b r k j _ _ _
    exact C.const _ true
  · intro τ b r k u _ _ _ ih
    exact ih
  intro τ b r k f u hr _ hf hu ih jh
  exact (lamCode hf).cond (d.code (hf.tmApp hu) ((hn.reindex r).rebase hr)) (ih.and jh)

def lifted (a : Roots A) : Recognizer (Named A) where
  check t := ⟨accept d t, sound d t, full d a⟩
  code u n := acceptCode d u n

include d in
theorem sufficient (a : Roots A) (c : Unique A) (h : Initial A) : ProtectBeta.Goal := by
  obtain ⟨e⟩ := enumerable.mp (recognized d)
  exact Anchors.sufficient (lifted e (mergedRoots a d))
    (unique (mergedRoots a d) (mergedUnique c d)) (covers (mergedComplete a d h))

end FrontierResearch.Names
