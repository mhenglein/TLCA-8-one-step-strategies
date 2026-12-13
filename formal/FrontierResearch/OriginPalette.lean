import FrontierResearch.OriginKeep

/-! For a known positive return time the marked sequence is finite
at multiples of that time. One finite test decides survival. -/
namespace FrontierResearch.Origin
open Term
variable {a b u v x y z : Term}

open Block

def paint (l : List Nat) : Beta.Tm → List Term
  | .var i => [var i]
  | .lam b => l.flatMap fun i => (paint l b).map (lam i)
  | .app f a => l.flatMap fun i => (paint l f).flatMap fun g => (paint l a).map (app i g)

variable {s : Beta.Tm} {l : List Nat} {L : List Mark} {k : Nat}

theorem useApp {i f a} : Uses l (app i f a) ↔ i ∈ l ∧ Uses l f ∧ Uses l a := by
  simp only [Uses,marks,List.forall_mem_cons,List.forall_mem_append]

theorem useLam {i b} : Uses l (lam i b) ↔ i ∈ l ∧ Uses l b := by
  simp [Uses,marks]

theorem member : x ∈ paint l s ↔ raw x = s ∧ Uses l x := by
  induction s generalizing x with
  | var i =>
    cases x <;> simp [paint,raw,Uses,marks]
  | lam b ih =>
    simp only [paint,List.mem_flatMap,List.mem_map,ih]
    cases x <;> simp [raw,useLam] <;> grind
  | app f a ih jh =>
    simp only [paint,List.mem_flatMap,List.mem_map,ih,jh]
    cases x <;> simp [raw,useApp] <;> grind

theorem repeatAt {α : Type} (l : List α) (f : Nat → α)
    (h : ∀ i, i ≤ l.length → f i ∈ l) :
    ∃ i j, i < j ∧ j ≤ l.length ∧ f i = f j := by
  apply Classical.byContradiction
  intro n
  let w := (List.range (l.length+1)).map f
  have a : w.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j _ b ij
    simp only [w,List.getElem_map,List.getElem_range]
    exact fun e => n ⟨i,j,ij,by simp [w] at b; omega,e⟩
  have g : w ⊆ l := by
    intro x m
    obtain ⟨i,b,rfl⟩ := List.mem_map.mp m
    exact h i (Nat.le_of_lt_succ (List.mem_range.mp b))
  have := a.length_le_of_subset g
  simp [w] at this
  omega

theorem add (x i j) : run x (i+j) = run (run x i) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg dev ih

theorem forever {i j} (h : i < j) (e : run x i = run x j)
    (m : L ⊆ marks (run x i)) : Survives x L := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases a : n ≤ j
    · rw [e] at m
      exact m.trans (fewer _ a)
    have p := ih (i+(n-j)) (by omega)
    rw [add,e,← add, Nat.add_sub_of_le (by omega)] at p
    exact p

theorem threshold (p : Period s k) (m : x ∈ paint l s) :
    Survives x L ↔ L ⊆ marks (run x ((paint l s).length * (k+1))) := by
  refine ⟨fun h => h _,fun h => ?_⟩
  obtain ⟨r,g⟩ := member.mp m
  have mem (i : Nat) : run x (i*(k+1)) ∈ paint l s := by
    exact member.mpr ⟨by rw [rawRun,r,Phase.back p],g.sub (fewer x (Nat.zero_le _))⟩
  obtain ⟨i,j,a,b,c⟩ := repeatAt (paint l s) (fun i => run x (i*(k+1))) fun i _ => mem i
  exact forever (Nat.mul_lt_mul_of_pos_right a (Nat.zero_lt_succ k)) c
    (h.trans (fewer x (Nat.mul_le_mul_right (k+1) (Nat.le_trans (Nat.le_of_lt a) b))))

def test (l : List Nat) (L : List Mark) (s : Beta.Tm) (k : Nat) :=
  let w := paint l s
  w.any fun x => decide (L ⊆ marks (run x (w.length * (k+1))))

theorem exactTest (p : Period s k) : test l L s k = true ↔ Keeps l L s := by
  simp only [test,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨x,m,g⟩
    exact ⟨_,(member.mp m).1,(member.mp m).2,(threshold p m).mpr g⟩
  rintro ⟨x,a,b,c⟩
  exact ⟨_,member.mpr ⟨a,b⟩,c _⟩

end FrontierResearch.Origin
