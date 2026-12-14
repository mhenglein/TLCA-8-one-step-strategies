import FrontierResearch.LayersLineDistance

/-! The periodic cycles form a line, but delaying the root builds
two large components at once. These terms need not be periodic. -/
namespace FrontierResearch.LayersLine
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Diagonal (size ClosedAt Closed)
open Tail (G)
open Ray (stage develops)
open Phase (Around Adj)
open Delay (E closedE swap)
open Root (Member)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v t s : Tm} {i j n k l : Nat} {b c : Bool} {a q r : Int}

theorem weight (b i) : i ≤ size (stack b i) := by
  induction i using stack.induct with
  | case4 n ih => rw [stack,E,size,size,size]; omega
  | _ => cases b <;> decide

theorem grow (b) (h : i ≤ j) : G.Red (stack b i) (stack b j) := by
  induction h with
  | refl => exact .nil _
  | step _ ih => exact ih.trans (.one (Ray.edge (step _ _)))

theorem layers (b i n) : stack b (i+3*n) = Delay.layers n (stack b i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,← Nat.add_assoc,stack,ih]; rfl

theorem straight (b i j) (h : n ≤ size (pair b i j)) :
    High n (core b n) (pair b i j) := by
  let m := n+1
  have a := grow (!b) (show 1 ≤ j+3*m by unfold m; omega)
  have c := grow b (show n+3 ≤ i+3*m by unfold m; omega)
  have d : n ≤ size (stack b (n+3)) := Nat.le_trans (by omega) (weight _ _)
  have f : n ≤ size (stack (!b) (j+3*m)) := Nat.le_trans (by unfold m; omega) (weight _ _)
  refine (byLeft a d).trans ((byRight c f).trans ?_)
  rw [layers,layers]
  exact Trap.peel (closed _ _) (closed _ _) h m

theorem opposite (b i j) (h : n ≤ size (pair (!b) i j)) :
    High n (core b n) (pair (!b) i j) := by
  have z : n ≤ size (pair b (j+3) i) := by
    simp only [pair,Bool.not_not,size,stack,E] at *
    omega
  exact (straight b _ _ z).trans (.one ⟨Ray.edge (peel _ _ _).step,z⟩)

theorem detour (b c i j) (h : n ≤ size (pair c i j)) :
    High n (core b n) (pair c i j) := by
  by_cases e : c = b
  · subst c
    exact straight _ _ _ h
  have g : c = !b := by cases c <;> cases b <;> simp_all
  subst c
  exact opposite _ _ _ h

theorem coreMember (b n) : Member (rep 0) (core b n) := by
  rw [← coreRep]
  exact allIntegers _

theorem big (b n) : n ≤ size (core b n) := by
  rw [core,pair,size]
  have := weight b (n+3)
  omega

theorem infinite : Infinite (rep 0) := by
  intro l
  obtain ⟨n,h⟩ := limit l
  exact ⟨_,(coreMember true n).1,(coreMember true n).2,
    fun m => Nat.not_lt_of_le (big _ _) (h _ m)⟩

theorem escape : EscapeAt (rep 0) := by
  intro l
  obtain ⟨n,h⟩ := limit l
  refine ⟨_,(coreMember true n).1,(coreMember true n).2,
    fun m => Nat.not_lt_of_le (big _ _) (h _ m),terms 0 n,fun t o a p => ?_⟩
  obtain ⟨_,b,i,j,rfl,_⟩ := covers ⟨a,p⟩
  have k : n ≤ size (pair b i j) := Nat.le_of_not_gt fun lt =>
    o (bounded ⟨closed _ _,closed _ _⟩ (Nat.le_of_lt lt))
  exact (detour _ _ _ _ k).avoid h

theorem accepts (a : Same G (rep 0) x) (p : Period x i) (n : Nat) :
    ∃ b, ∀ h, b ≤ h → Sphere.check x i n h = true := by
  apply Sphere.full p
  apply Sphere.forward p _ n
  intro _ l
  obtain ⟨s,c,d,e,f,g⟩ := escape l
  exact ⟨s,tr G (sym G a) c,d,e,f,fun t o r => g t o (tr G a r)⟩

/-- One periodic class with a unique middle cycle for all radii,
and a common source for the finite layers at every radius. -/
theorem exampleClass :
    Infinite (rep 0) ∧ EscapeAt (rep 0) ∧
    (∀ q, Member (rep 0) (rep q)) ∧
    (∀ t, Member (rep 0) t → ∃ q, Around t (rep q)) ∧
    (∀ q r n, Walk n (rep q) (rep r) ↔ q - n ≤ r ∧ r ≤ q + n) ∧
    (∀ a n t, Member (rep 0) t →
      ((Walk n (rep (a-n)) t ∧ Walk n t (rep (a+n))) ↔ Around t (rep a))) ∧
    ∀ x k, Same G (rep 0) x → Period x k → ∀ n, ∃ b, ∀ h, b ≤ h →
      Sphere.check x k n h = true :=
  ⟨infinite,escape,line.1,line.2.1,isometry,fun a n _ => midpoint a n,fun _ _ => accepts⟩

end FrontierResearch.LayersLine
