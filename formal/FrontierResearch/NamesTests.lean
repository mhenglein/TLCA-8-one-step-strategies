import FrontierResearch.NamesCover

/-! Use bounded tests for priority. Their negations refer only to
a finite prefix of one of the two enumerations. -/
namespace FrontierResearch.Names
open Beta Tm Strategy Cofinal Protect Block Eff Anchors
open Tail (G dev)
open Ray (stage targets develops)
open Ends (Infinite EscapeAt)
open Ends.Root (Member Stable)

variable {x y z u v t g f b : Tm} {A : Tm → Prop} {l m : List Tm} {i j : Nat}

variable {δ : Type} {a n k : δ → Nat} {w : δ → Tm} {s : δ → List Tm}
variable (d : Recognizer A)

theorem rootCode (h : C a w) : C a (fun i => root (w i)) := by
  apply h.casesTm
  · intro τ r j _ e
    exact (C.const _ false).congr fun i => by rw [e]; rfl
  · intro τ r y _ e
    exact (C.const _ false).congr fun i => by rw [e]; rfl
  intro τ r u v f _ e
  apply f.casesTm
  · intro σ b j _ g
    exact (C.const _ false).congr fun i => by rw [e,g]; rfl
  · intro σ b y _ g
    exact (C.const _ true).congr fun i => by rw [e,g]; rfl
  intro σ b x y _ _ g
  exact (C.const _ false).congr fun i => by rw [e,g]; rfl

theorem branch (p : Bool) (q : Prop) : (p = false ∨ q) ↔ (p = true → q) := by
  cases p <;> simp

def old (t : Tm) (k : Nat) :=
  (d.check t).test k &&
    (List.range k).all fun j => (syntaxCover.lists.atDepth j).all fun l =>
      !((test l).test j && decide (t ∈ l))

theorem oldSpec : Early d t ↔ ∃ k, old d t k = true := by
  simp only [old,Early,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',
    Bool.and_eq_false_iff,decide_eq_false_iff_not]
  simp only [branch]

theorem oldCode (hw : C a w) (hk : C a k) :
    C a (fun i => old d (w i) (k i)) := by
  apply (d.code hw hk).and
  apply hk.range.all (g := fun i j => (syntaxCover.lists.atDepth j).all fun l =>
    !((test l).test j && decide (w i ∈ l)))
  have n := C.arg a Nat
  apply (Covered.lists Covered.termsCover n).all (g := fun i l =>
    !((test l).test i.2 && decide (w i.1 ∈ l)))
  have j := C.arg (extra a Nat) (List Tm)
  exact ((testCode j (n.carry _)).and (((hw.carry Nat).carry _).memL j)).not

def least (l : List Tm) (t : Tm) :=
  decide (t ∈ l) && (root t && l.all fun v => !root v || decide (code t ≤ code v))

theorem leastSpec : least l t = true ↔ MinRoot l t := by
  simp [least,MinRoot,List.all_eq_true,branch]

theorem leastCode (hs : C a s) (hw : C a w) :
    C a (fun i => least (s i) (w i)) := by
  have j := C.arg a Tm
  exact (hw.memL hs).and ((rootCode hw).and
    (hs.all (g := fun i v => !root v || decide (code (w i) ≤ code v))
      ((rootCode j).not.or ((hw.num.carry _).le j.num))))

def fresh (t : Tm) (k : Nat) :=
  (syntaxCover.lists.atDepth k).any fun l => (test l).test k && (least l t &&
    l.all fun v => (List.range (k+1)).all fun j => !(d.check v).test j)

theorem freshSpec : Late d t ↔ ∃ k, fresh d t k = true := by
  simp only [Late,fresh,Report,List.any_eq_true,Bool.and_eq_true,leastSpec,List.all_eq_true,
    Bool.not_eq_true']
  simp only [and_assoc]

theorem freshCode (hw : C a w) (hk : C a k) :
    C a (fun i => fresh d (w i) (k i)) := by
  apply (Covered.lists Covered.termsCover hk).any (g := fun i l =>
    (test l).test (k i) && (least l (w i) &&
      l.all fun v => (List.range (k i+1)).all fun j => !(d.check v).test j))
  have l := C.arg a (List Tm)
  have m := hk.carry (List Tm)
  have t := C.arg (extra a (List Tm)) Tm
  have g := (m.succ.range.carry Tm).all (g := fun i j => !(d.check i.2).test j)
    (d.code (t.carry _) (C.arg _ Nat)).not
  exact (testCode l m).and ((leastCode l (hw.carry _)).and
    (l.all (g := fun i v => (List.range (k i.1+1)).all fun j => !(d.check v).test j) g))

theorem recognized : Enumerable (Merge d) := by
  have j := C.id (Tm × Nat)
  refine ⟨fun z => old d z.1 z.2 || fresh d z.1 z.2,
    (oldCode d j.fst j.snd).or (freshCode d j.fst j.snd),fun t => ?_⟩
  simp only [Merge,oldSpec,freshSpec,Bool.or_eq_true]
  exact exists_or.symm

end FrontierResearch.Names
