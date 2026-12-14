import FrontierResearch.LayersLineValue

/-! Every pair develops into a unique cycle indexed by its integer.
Symmetry exchanges q and 3-q. The two halves meet between 1 and 2. -/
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

def core (b : Bool) (n : Nat) := pair b (n+3) 1

def rep (q : Int) :=
  if 2 ≤ q then core true (q-2).toNat else core false (1-q).toNat

theorem coreThree (b n) : Period (core b n) 2 := by
  change star (star (star (pair b (n+3) 1))) = _
  rw [tick,wait (i := 2) (by decide),tick (i := 0),Bool.not_not]
  rfl

theorem coreRep (b n) : rep (value b (n+3) 1) = core b n := by
  cases b <;> simp only [value,rep,Bool.false_eq_true,↓reduceIte] <;>
    split <;> first | omega | congr 1; omega

theorem repValue (q) : At q (rep q) := by
  unfold rep
  split
  · exact ⟨true,_,_,rfl,by simp [value]; omega⟩
  exact ⟨false,_,_,rfl,by simp [value]; omega⟩

theorem repPeriodic (q) : Periodic (rep q) := by
  unfold rep
  split <;> exact ⟨_,coreThree _ _⟩

theorem one (e : star x = y) : Around x y := ⟨1,e⟩

theorem two (b i j) :
    Around (pair b (i+3) (j+2)) (pair b (i+2) (j+1)) := by
  refine (one (tick _ _ _)).trans (one ?_)
  rw [tick (!b) j (i+1),Bool.not_not]

theorem positive (b n j) :
    Around (pair b (n+j+3) (j+1)) (core b n) := by
  induction j with
  | zero => exact ⟨0,rfl⟩
  | succ j ih => exact (two b (n+j+1) j).trans ih

theorem large (b) (h : j+2 ≤ i) : ∃ n, Around (pair b i j) (core b n) := by
  obtain ⟨n,rfl⟩ : ∃ n, i = n+j+2 := ⟨i-(j+2),by omega⟩
  refine ⟨n,?_⟩
  cases j with
  | succ j => exact positive b n j
  | zero =>
    cases n with
    | zero => exact one (wait (i := 2) (by decide) _ _)
    | succ n =>
      refine (one (tick b n 0)).trans ((one (wait (i := 1) (by decide) _ _)).trans
        ((one (wait (i := 2) (by decide) _ _)).trans (one ?_)))
      rw [tick (!b) 0, Bool.not_not]
      rfl

theorem small {i j : Nat} (b) (h : i ≤ j+1) : ∃ n, Around (pair b i j) (core (!b) n) := by
  by_cases m : 3 ≤ i
  · obtain ⟨k,rfl⟩ : ∃ k, i = k+3 := ⟨i-3,by omega⟩
    obtain ⟨n,r⟩ := large (!b) (i := j+1) (j := k+1) (by omega)
    exact ⟨n,(one (tick b k j)).trans r⟩
  obtain ⟨n,r⟩ := small b (i := i+1) (j := j+1) (by omega)
  exact ⟨n,(one (wait (by omega) b j)).trans r⟩
termination_by 3-i
decreasing_by omega

theorem At.onto (p : At q x) : Around x (rep q) := by
  obtain ⟨b,i,j,rfl,rfl⟩ := p
  obtain ⟨c,n,r⟩ : ∃ c n, Around (pair b i j) (core c n) := by
    by_cases h : j+2 ≤ i
    · exact ⟨_,large b h⟩
    exact ⟨_,small b (by omega)⟩
  have g : At (value b i j) (pair b i j) := ⟨_,_,_,rfl,rfl⟩
  have z : At (value c (n+3) 1) (core c n) := ⟨_,_,_,rfl,rfl⟩
  rw [(g.phase r).unique z,coreRep]
  exact r

theorem sameCycle (p : At q x) (h : At r y) (d : Periodic y) :
    Around x y ↔ q = r := by
  refine ⟨fun e => (p.phase e).unique h,?_⟩
  rintro rfl
  exact p.onto.trans (h.onto.rev d)

theorem consecutive (q : Int) :
    ∃ x y, At q x ∧ At (q+1) y ∧ Periodic x ∧ Periodic y ∧ (Step x y ∨ Step y x) := by
  by_cases h : 2 ≤ q
  · let n := (q-2).toNat
    refine ⟨core true n,core true (n+1),⟨true,_,_,rfl,?_⟩,⟨true,_,_,rfl,?_⟩,
      ⟨_,coreThree _ _⟩,⟨_,coreThree _ _⟩,.inl (.appLeft (step true (n+3)))⟩ <;> simp [value,n] <;> omega
  by_cases k : q < 1
  · let n := (-q).toNat
    refine ⟨core false (n+1),core false n,⟨false,_,_,rfl,?_⟩,⟨false,_,_,rfl,?_⟩,
      ⟨_,coreThree _ _⟩,⟨_,coreThree _ _⟩,.inr (.appLeft (step false (n+3)))⟩ <;>
      simp [value,n] <;> omega
  have m : q = 1 := by omega
  subst q
  have e : star (core false 0) = pair true 2 1 := tick false 0 1
  have p : Periodic (pair true 2 1) := e ▸ (show Periodic (star (core false 0)) from
    ⟨_,Phase.shift (coreThree false 0) 1⟩)
  exact ⟨pair true 2 1,core true 0,⟨true,_,_,rfl,rfl⟩,⟨true,_,_,rfl,rfl⟩,
    p,⟨_,coreThree _ _⟩,.inl (.appLeft (step true 2))⟩

end FrontierResearch.LayersLine
