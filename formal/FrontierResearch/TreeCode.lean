import FrontierResearch.TreeSyntax
import FrontierResearch.Encoding

/-! A bijective Gödel numbering by three tags and triangular pairing. -/
namespace FrontierResearch.TreeCode
open Beta Tm Recursive Diagonal

theorem addRec : Binary Nat.add := by
  apply totalOfRun plus
  intro x
  change run plus x (x 0 + x 1)
  rw [Nat.add_comm]
  exact plusRun _

theorem triRec : Unary tri := by
  apply iterateRec _ (f := fun i v => v+i+1)
  · exact successor.sub (addRec.sub (projRec 1) (projRec 0))
  · intro i; rfl

theorem pairRec : Binary pair :=
  addRec.sub (triRec.sub addRec) (projRec 0)

theorem triple : Unary (fun n => 3*n) := by
  have h : Unary (fun n => n+(n+n)) := addRec.sub (projRec 0) (addRec.sub (projRec 0) (projRec 0))
  rw [show (fun n : Nat => 3*n) = (fun n => n+(n+n)) from funext fun _ => by omega]
  exact h

def coding : Coding where
  code := encode
  abs x := 3*x+1
  ap x y := 3*pair x y+2
  bound := Nat.succ
  absRec := successor.sub triple
  apRec := successor.sub (successor.sub (triple.sub pairRec))
  boundRec := successor
  absCode _ := rfl
  apCode _ _ := rfl
  large := large

theorem noBound (f : Nat → Nat) (hf : Unary f) :
    ∃ x, Closed x ∧ Join x B ∧ ∀ z, Multi x z → Multi B z → f (encode x) < size z :=
  coding.noBound f hf

theorem noSelector :
    ¬ ∃ F : Nat → Nat → Nat, Binary F ∧
      ∀ x, Closed x → Join x B →
        ∃ z, Multi x z ∧ Multi B z ∧ F (encode x) (encode B) = encode z := by
  rintro ⟨F,h,good⟩
  exact coding.noSelector F h good

end FrontierResearch.TreeCode
