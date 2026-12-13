import FrontierResearch.TailHub

/-! A finite list can obstruct the future of an orbit only if it
repeats. In that case every orbit meeting it visits the cycle. -/
namespace FrontierResearch.Tail
open Beta Cofinal Protect DirectedReturn
variable (h : Guide) {x z : Tm}

def Periodic (x : Tm) := ∃ i, atN h x (i+1) = x
def Simple (x : Tm) := ∀ i, ¬ Periodic h (atN h x i)

theorem shift (i) (r : Periodic h x) : Periodic h (atN h x i) := by
  obtain ⟨j,m⟩ := r
  exact ⟨j,by rw [← add,Nat.add_comm,add,m]⟩

theorem late (r : Periodic h x) (n : Nat) : ∃ i, n ≤ i ∧ atN h x i = x := by
  obtain ⟨j,m⟩ := r
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,rfl⟩
  | succ n ih =>
    obtain ⟨i,k,u⟩ := ih
    exact ⟨i+(j+1),by omega,by rw [add,u,m]⟩

theorem cycleTarget (agree : Agrees h) (q : Table Tm) (e : Same G x z) (r : Recurrent G z)
    (per : Periodic h z) : Target h q x z := by
  intro u s
  obtain ⟨i,j,m⟩ := meetClass h agree r (refl G z) (tr G (sym G e) s)
  obtain ⟨k,n,t⟩ := late h per (i+1)
  have eq : atN h u (j+(k-i)) = z := by
    rw [add,← show atN h z i = atN h u j from m,← add,show i+(k-i)=k by omega,t]
  refine ⟨j+(k-i)-1,?_⟩
  rw [show j+(k-i)-1+1 = j+(k-i) by omega,eq]
  exact .nil _

theorem simpleTail (s : Simple h z) (i : Nat) : Simple h (atN h z i) :=
  fun j => by rw [← add]; exact s _

theorem avoidList (s : Simple h z) (l : List Tm) :
    ∃ n, ∀ i, n ≤ i → atN h z i ∉ l := by
  induction l with
  | nil => exact ⟨0,fun _ _ => List.not_mem_nil⟩
  | cons u l ih =>
    obtain ⟨n,r⟩ := ih
    by_cases a : ∃ j, atN h z j = u
    · obtain ⟨j,rfl⟩ := a
      refine ⟨max n (j+1),fun i m v => ?_⟩
      have eq := (List.mem_cons.mp v).resolve_right (r _ (by omega))
      exact s j ⟨i-j-1,by rw [← add,show j+(i-j-1+1)=i by omega,eq]⟩
    exact ⟨n,fun i m v => a ⟨i,(List.mem_cons.mp v).resolve_right (r _ m)⟩⟩

theorem moves (s : Simple h z) (i) : G.Edge (atN h z i) (atN h z (i+1)) :=
  (follow h _).resolve_left fun b => s i ⟨0,b.2⟩

end FrontierResearch.Tail
