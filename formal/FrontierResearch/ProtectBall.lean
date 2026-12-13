import FrontierResearch.ProtectCode

/-! A concrete family of tests. Every bound gives an unbounded strategy
construction. The bound controls only which pairs get early protection. -/
namespace FrontierResearch.Protect
open Cofinal Eff
variable {α : Type} (g : System α) {x y z : α}

def ball (x : α) : Nat → List α
  | 0 => [x]
  | n+1 => ball x n ++ (ball x n).flatMap g.next

theorem center (x : α) (n) : x ∈ ball g x n := by
  induction n with
  | zero => exact .head _
  | succ n ih => exact List.mem_append.mpr (.inl ih)

theorem grow {n m} (h : n ≤ m) : ball g x n ⊆ ball g x m := by
  induction h with
  | refl => exact List.Subset.refl _
  | step _ ih => exact fun _ e => List.mem_append.mpr (.inl (ih e))

theorem endStep {n} (a : y ∈ ball g x n) (e : g.Edge y z) : z ∈ ball g x (n+1) :=
  List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨_,a,e⟩))

theorem firstStep {n} (a : z ∈ ball g y n) (e : g.Edge x y) : z ∈ ball g x (n+1) := by
  induction n generalizing z with
  | zero =>
    have h : z = y := List.mem_singleton.mp a
    exact h.symm ▸ endStep g (center g x 0) e
  | succ n ih =>
    rcases List.mem_append.mp a with h|h
    · exact grow g (Nat.le_succ _) (ih h)
    obtain ⟨v,m,k⟩ := List.mem_flatMap.mp h
    exact endStep g (ih m) k

theorem red {n} (a : y ∈ ball g x n) : g.Red x y := by
  induction n generalizing y with
  | zero =>
    have h : y = x := List.mem_singleton.mp a
    exact h.symm ▸ Path.nil _
  | succ n ih =>
    rcases List.mem_append.mp a with h|h
    · exact ih h
    obtain ⟨v,m,k⟩ := List.mem_flatMap.mp h
    exact (ih m).trans (.one k)

variable [DecidableEq α]


/-- A shortest path in a finite cone needs fewer edges than vertices.
Delete the current start from the list of still allowable internal vertices. -/
theorem shorten {x y : α} (l : List α) (r : Path (fun u v => g.Edge u v ∧ u ∈ l) x y) :
    y ∈ ball g x l.length := by
  generalize hn : l.length = n
  induction n using Nat.strongRecOn generalizing x l with
  | ind n ih =>
  subst n
  cases r with
  | nil => exact center g _ _
  | @cons _ b _ e tail =>
    have cut : ∃ z, g.Edge x z ∧ Path (fun u v => g.Edge u v ∧ u ∈ l.erase x) z y := by
      suffices ∀ v, Path (fun u w => g.Edge u w ∧ u ∈ l) v y →
          Path (fun u w => g.Edge u w ∧ u ∈ l.erase x) v y ∨
          ∃ z, g.Edge x z ∧ Path (fun u w => g.Edge u w ∧ u ∈ l.erase x) z y by
        exact (this b tail).elim (fun h => ⟨b,e.1,h⟩) id
      clear tail ih
      intro v p
      induction p with
      | nil => exact .inl (.nil _)
      | @cons u w _ h _ ih =>
        rcases ih with k|k
        · by_cases eq : u = x
          · exact .inr ⟨_,eq ▸ h.1,k⟩
          exact .inl (.cons ⟨h.1,(List.mem_erase_of_ne eq).mpr h.2⟩ k)
        exact .inr k
    obtain ⟨z,az,h⟩ := cut
    have lt : (l.erase x).length < l.length := by
      rw [List.length_erase_of_mem e.2]
      have := List.length_pos_of_mem e.2
      omega
    have b := firstStep g (ih _ lt _ h rfl) az
    exact grow g (by rw [List.length_erase_of_mem e.2]; have := List.length_pos_of_mem e.2; omega) b

theorem finiteBall (l : List α) (r : g.Red x y) (h : ∀ u, g.Red x u → u ∈ l) :
    y ∈ ball g x l.length := by
  apply shorten
  apply r.snocInd (motive := fun t => Path (fun u v => g.Edge u v ∧ u ∈ l) x t) (.nil _)
  intro a b xa e k
  exact e.trans (.one ⟨k,h a xa⟩)

def within (n : Nat) (x y : α) :=
  (ball g x n).any fun z => decide (z ∈ ball g y n)

def near (limit : α → α → Nat) : Test g where
  close x y := within g (limit x y) x y
  sound := by
    intro x y e
    obtain ⟨z,r,s⟩ := List.any_eq_true.mp e
    exact ⟨_,red g r,red g (of_decide_eq_true s)⟩
  self x := List.any_eq_true.mpr ⟨x,center g _ _,decide_eq_true (center g _ _)⟩

variable [Numbered α] {δ : Type} {c n : δ → Nat} {u v : δ → α}
omit [DecidableEq α] in
theorem ballCode (d : Development g) (hu : C c u) (hn : C c n) :
    C c (fun i => ball g (u i) (n i)) := by
  refine C.iter (fun i => ball g (u i)) (hu.cons (C.const _ [])) ?_ hn
  let A (z : δ × Nat) := TreeCode.pair (c z.1) (TreeCode.pair z.2 (code (ball g (u z.1) z.2)))
  have h : C A (fun z => ball g (u z.1) z.2) := C.right.rebase C.right
  exact h.append (h.flatMap (g := fun _ => g.next) (d.next.eval (C.arg A α)))

def Budget (limit : α → α → Nat) :=
  ∀ {δ : Type} {c : δ → Nat} {u v : δ → α}, C c u → C c v →
    C c (fun i => limit (u i) (v i))

theorem effectiveNear {limit : α → α → Nat} (d : Development g) (h : Budget limit) :
    Effective (near g limit) := by
  intro δ c x y hx hy
  have k := h hx hy
  exact (ballCode g d hx k).any
    (g := fun i z => decide (z ∈ ball g (y i) (limit (x i) (y i))))
    ((C.arg c α).memL ((ballCode g d hy k).carry _))

end FrontierResearch.Protect
