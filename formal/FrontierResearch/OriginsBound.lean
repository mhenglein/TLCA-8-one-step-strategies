import FrontierResearch.OriginsInside

/-! A surviving prefix avoids the enlarged list even at its last vertex.
The first hit bounds its length. No assumption about later visits is needed. -/
namespace FrontierResearch.Origins
open Beta Tm Cofinal Strategy Protect Block Ends Count
open Tail (G)
open Ray (stage develops targets)
open Root (Member)
open LiftHead (Walk Shadow Watched)
open Context (ClearCycle)
variable {x y z u v w a b t f g : Tm} {n m k i j : Nat} {l d : List Tm}

def Safe (l : List Tm) (n : Nat) (x : Tm) :=
  ∀ i, i ≤ n → ∀ y, Walk i x y → y ∉ l

theorem tail (e : Head x y) (r : Safe l (n+1) x) : Safe l n y :=
  fun i a _ b => r (i+1) (Nat.succ_le_succ a) _ (.cons e b)

theorem along (w : Walk n x y) (a : Safe l n x) : Along l x y := by
  induction w with
  | nil => exact .nil _
  | cons e _ ih => exact .cons ⟨e,a 0 (Nat.zero_le _) _ (.nil _)⟩ (ih (tail e a))

theorem finiteLimit {P : Tm → Prop} (s : List Tm)
    (h : ∀ x ∈ s, P x → ∃ y ∈ l, Path Head x y) :
    ∃ n, ∀ x ∈ s, P x → ∀ m, Safe l m x → m < n := by
  induction s with
  | nil => exact ⟨0,by simp⟩
  | cons x s ih =>
    obtain ⟨k,b⟩ := ih fun z j => h z (.tail _ j)
    by_cases p : P x
    · obtain ⟨y,j,r⟩ := h x (.head _) p
      obtain ⟨a,w⟩ := ReturnHead.length r
      refine ⟨a+k+1,fun z i c m f => ?_⟩
      rcases List.mem_cons.mp i with rfl|q
      · have g := Nat.lt_of_not_ge (fun d => f a d _ w j)
        omega
      have := b _ q c m f
      omega
    refine ⟨k,fun z i c m f => b z ?_ c m f⟩
    exact (List.mem_cons.mp i).resolve_left (fun e => p (e ▸ c))

def Catches (x : Tm) (l : List Tm) :=
  ∀ t, Member x t → ∃ y ∈ l, Path Head t y

theorem bound (p : Period t k) (a : Member x t) (c : Catches x l) :
    ∃ n, ∀ j m, Safe l m (stage t j) → m < n := by
  obtain ⟨n,b⟩ := finiteLimit (P := Member x) ((List.range (k+1)).map (stage t))
    (l := l) fun v _ => c v
  refine ⟨n,fun j => b _ ?_ (Seal.phaseMember a j)⟩
  obtain ⟨i,h,e⟩ := hit p j
  exact List.mem_map.mpr ⟨i,h,e.symm⟩

theorem pending (r : Along l x y) (h : ¬ Miss l x) : ¬ Miss l y := by
  induction r with
  | nil => exact h
  | cons e _ ih =>
    apply ih
    intro b
    apply h
    intro v i w
    cases w with
    | nil => exact e.2 i
    | cons j q => cases e.1.unique j; exact b _ i q

theorem start (b : x ∉ l) : Safe l 0 x := by
  intro i h z p
  cases p with
  | nil => exact b
  | cons => omega

theorem before (e : Head x y) (a : x ∉ l) (p : Safe l n y) : Safe l (n+1) x := by
  intro i h z w
  cases w with
  | nil => exact a
  | cons r w => cases e.unique r; exact p _ (Nat.le_of_succ_le_succ h) _ w

end FrontierResearch.Origins
