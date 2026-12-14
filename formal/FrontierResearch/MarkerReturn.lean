import FrontierResearch.MarkerReflect

/-! Choose an eventual head cycle and minimize the marker depth there. Neither its period nor a time of last entry is an input. -/
namespace FrontierResearch.Marker
open Beta Tm Cofinal Strategy Protect Block Ends Count Context Passage
open Diagonal (size ClosedAt Closed)
open Tail (G)
open Seal (fill put binder unchanged)
open Root (Member)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b f g t : Tm} {k i j n m o : Nat}

def Returns (x : Tm) := ∀ y, Path Head x y → Path Head y x

theorem Returns.next (s : Returns x) (r : Path Head x y) : Returns y :=
  fun _ p => (s _ (r.trans p)).trans r

theorem settle (l : List Tm) (h : ∀ z, Path Head x z → z ∈ l) :
    ∃ y, Path Head x y ∧ Returns y := by
  induction l generalizing x with
  | nil => exact (List.not_mem_nil (h _ (.nil _))).elim
  | cons a l ih =>
    by_cases u : ∃ y, Path Head x y ∧ ¬ Path Head y a
    · obtain ⟨y,r,p⟩ := u
      obtain ⟨z,b,t⟩ := ih (x := y) (fun v e =>
        (List.mem_cons.mp (h v (r.trans e))).resolve_left (fun f => p (f ▸ e)))
      exact ⟨z,r.trans b,t⟩
    have v : ∀ z, Path Head x z → Path Head z a :=
      fun z e => Classical.byContradiction fun n => u ⟨z,e,n⟩
    have t := v _ (.nil _)
    exact ⟨a,t,fun _ e => v _ (t.trans e)⟩

theorem least {p : Nat → Prop} (h : p n) : ∃ i, p i ∧ ∀ j, p j → i ≤ j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases c : ∃ j, j < n ∧ p j
    · obtain ⟨j,b,a⟩ := c
      exact ih j b a
    exact ⟨n,h,fun j a => Nat.le_of_not_gt (fun e => c ⟨j,e,a⟩)⟩

def Bottom (k n : Nat) (x : Tm) :=
  Returns x ∧ ∀ y, Path Head x y → ∀ j, Depth k y j → n ≤ j

theorem descend (h : Bottom k n x) (e : Path Head x y) : Bottom k n y :=
  ⟨h.1.next e,fun _ p => h.2 _ (e.trans p)⟩

theorem bottom (p : Linear k x) (l : List Tm) (h : ∀ y, G.Red x y → y ∈ l) :
    ∃ y n, Path Head x y ∧ Depth k y n ∧ Bottom k n y := by
  obtain ⟨y,r,b⟩ := settle l (fun z e => h z (headRed e))
  obtain ⟨i,j⟩ := measured (p _ (headRed r))
  let P (m : Nat) := ∃ z, Path Head y z ∧ Depth k z m
  obtain ⟨m,⟨z,g,d⟩,a⟩ := least (p := P) (n := i) ⟨y,.nil _,j⟩
  exact ⟨z,m,r.trans g,d,b.next g,fun _ q _ t => a _ ⟨_,g.trans q,t⟩⟩

theorem repeated (h : Bottom k (i+1) (fill k a x)) (p : Linear k (fill k a x))
    (d : Depth k a i) (c : ClosedAt (k+1) x) (v : Visit k x) :
    Linear k x ∧ Often k x := by
  have linear : Linear k x := by
    intro y r
    obtain ⟨_,b⟩ := measured (p _ (Seal.forward _ _ r))
    exact (recover d (Seal.within c r) b).1
  refine ⟨linear,fun y r => ⟨x,?_,v⟩⟩
  have forward : Path Head (fill k a x) (fill k a y) :=
    followPath (F := fill k a) (fun e => e.sub _) r
  suffices ∀ z, Path Head (fill k a z) (fill k a x) → Path Head x z → Path Head z x from
    this y (h.1 _ forward) r
  intro z q
  generalize w : fill k a z = u at q
  generalize t : fill k a x = v' at q
  induction q generalizing z with
  | nil =>
    intro s
    rw [read d (Seal.within c (headRed s)) c (w.trans t.symm)]
    exact .nil _
  | cons e _ ih =>
    intro s
    have f : Path Head (fill k a x) (fill k a z) :=
      followPath (F := fill k a) (fun e => e.sub _) s
    obtain ⟨m,j⟩ := measured (p _ (headRed f))
    have b := h.2 _ f m j
    have g := (recover d (Seal.within c (headRed s)) j).2
    obtain ⟨z',a',u⟩ := pull (w.symm ▸ e) (fun r => by have := g r; omega)
    exact .cons a' (ih z' u t (s.trans (.one a')))

end FrontierResearch.Marker
