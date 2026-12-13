import FrontierResearch.SwitchPair

/-! No total computable test, even one required to be sound only
on distinct closed recurrent forks, can catch all those pairs. -/
namespace FrontierResearch.Switch
open Beta Tm Diagonal Strategy Enumeration DirectedBeta ProtectBeta Protect Eff
local infixl:70 " ⬝ " => Tm.app

def Decider (t : Tm → Tm → Bool) :=
  ∀ {δ : Type} {c : δ → Nat} {x y : δ → Tm}, C c x → C c y →
    C c (fun i => t (x i) (y i))

def answer (t : Tm → Tm → Bool) (a : Tm) :=
  let n := numeral (TreeCode.encode a)
  if t (left a n) (right a n) then 0 else 1

theorem answerCode {t} (e : Decider t) : C code (answer t) := by
  have i := C.id Tm
  have n : C code (fun x : Tm => numeral (TreeCode.encode x)) := by
    have u := C.loop (Boxes.spine 1 (var 0)) (C.input (code : Tm → Nat))
      (fun _ h => (C.const _ (var 1)).tmApp h)
    exact u.tmLam.tmLam
  have p := ((C.const _ (layer G)).tmApp i).tmApp n
  have l := (p.tmApp (C.const _ ident)).tmApp (C.const _ swap)
  have r := (p.tmApp (C.const _ swap)).tmApp (C.const _ ident)
  exact (e l r).cond (C.const _ 0) (C.const _ 1)

/-- The input is the code of the protected program. This is a
numerical diagonal, with no test of whether a term is recurrent. -/
theorem againstAt {t} (e : Decider t) :
    ∃ a n, Pair (left a n) (right a n) ∧
      (Converts (left a n) (right a n) ↔ t (left a n) (right a n) = false) := by
  obtain ⟨r,c,k⟩ := Recursive.unaryProgram (answerCode e).onTrees
  obtain ⟨a,d,s,l⟩ := Switch.literal c
  let n := numeral (TreeCode.encode a)
  have m := k (TreeCode.encode a)
  rw [TreeCode.inverse_encode] at m
  have h : Multi (a ⬝ ident ⬝ n) (numeral (answer t a)) :=
    Strategy.trans (l.app (.refl _)) m
  have u := closedNumeral (TreeCode.encode a)
  have v := numeralStar (TreeCode.encode a)
  refine ⟨a,n,?_⟩
  change Multi _ (numeral (if t (left a n) (right a n) then 0 else 1)) at h
  cases q : t (left a n) (right a n) with
  | true =>
    rw [q,if_pos rfl] at h
    have z := modeZero h
    exact ⟨pair d u s v (.inl z),bothFalse (separate d z) (by decide)⟩
  | false =>
    rw [q,if_neg (by decide)] at h
    have z := modeOne h
    exact ⟨pair d u s v (.inr z),fun _ => rfl,fun _ => converted (linked d u z)⟩
where
  bothFalse {P Q : Prop} (p : ¬ P) (q : ¬ Q) : P ↔ Q :=
    ⟨fun h => (p h).elim,fun h => (q h).elim⟩

theorem against {t} (e : Decider t) :
    ∃ x y, Pair x y ∧ (Converts x y ↔ t x y = false) := by
  obtain ⟨a,n,p⟩ := againstAt e
  exact ⟨left a n,right a n,p⟩

theorem missed {t} (e : Decider t) (sound : ∀ x y, Pair x y → t x y → Converts x y) :
    ∃ x y, Pair x y ∧ Converts x y ∧ t x y = false := by
  obtain ⟨x,y,p,h⟩ := against e
  have f : t x y = false := by
    cases q : t x y with
    | false => rfl
    | true => exact (Bool.noConfusion (q.symm.trans (h.mp (sound _ _ p q))))
  exact ⟨_,_,p,h.mpr f,f⟩

/-- The positive result for variable radii cannot cover all recurrent
forks through its overlap test alone. This makes no assertion about
what the resulting orbit program does on its exceptional inputs. -/
theorem far (b : Nat → Nat → Nat) (hb : Recursive.Binary b) :
    ∃ x y, Pair x y ∧ Converts x y ∧
      ∀ z, z ∈ ball betaSystem x (b (TreeCode.encode x) (TreeCode.encode y)) →
        z ∉ ball betaSystem y (b (TreeCode.encode x) (TreeCode.encode y)) := by
  let r (x y : Tm) := b (TreeCode.encode x) (TreeCode.encode y)
  have d : Development betaSystem := ⟨syntaxOps.steps,syntaxOps.star⟩
  let test := near betaSystem r
  have e : Decider test.close := effectiveNear _ d (limit := r) fun hu hv => hu.num.binary hv.num hb
  have sound (x y) (_ : Pair x y) (h : test.close x y) : Converts x y := by
    obtain ⟨z,u,v⟩ := test.sound _ _ h
    exact (converted (ofPath u)).trans (graph.reverse (converted (ofPath v)))
  obtain ⟨x,y,p,m,k⟩ := missed e sound
  refine ⟨x,y,p,m,fun z u v => ?_⟩
  have h : test.close x y = true := List.any_eq_true.mpr ⟨z,u,decide_eq_true v⟩
  simp [h] at k

end FrontierResearch.Switch
