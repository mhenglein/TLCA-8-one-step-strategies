import FrontierResearch.BlockExample

/-! Developing a whole finite path synchronously turns it into a
path of periodic points. A common shift can preserve both endpoints. -/
namespace FrontierResearch.Phase
open Beta Strategy Cofinal Protect Tail Block
open Ray (Repeats stage develops)
variable {u v x y z : Tm} {k n : Nat}

def Adj (x y : Tm) := Periodic x ∧ Periodic y ∧ Par x y

theorem shift (r : Period x k) (n : Nat) : Period (stage x n) k := by
  unfold Period
  rw [← Ray.add,cycle r]

theorem eventual (h : Repeats x) : ∃ n, ∀ i, n ≤ i → Periodic (stage x i) := by
  obtain ⟨n,k,e⟩ := h
  rw [Ray.add] at e
  refine ⟨n,fun i a => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [Ray.add]
  exact ⟨k,shift e j⟩

/-- A path with at most n edges. Each edge joins two periodic terms. -/
inductive Short : Nat → Tm → Tm → Prop where
  | nil (x : Tm) (n : Nat) : Short n x x
  | cons {x y z : Tm} {n : Nat} : Adj x y → Short n y z → Short (n+1) x z

theorem Short.weaken (p : Short k x y) (l : k ≤ n) : Short n x y := by
  induction p generalizing n with
  | nil => exact .nil _ _
  | cons e _ ih =>
    cases n with
    | zero => omega
    | succ _ => exact .cons e (ih (by omega))

theorem Short.snoc (p : Short k x y) (e : Adj y z) : Short (k+1) x z := by
  induction p with
  | nil => exact .cons e (.nil _ _)
  | cons a _ ih => exact .cons a (ih e)

theorem Short.path (p : Short k x y) : Path Adj x y := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons e ih

theorem Adj.track (e : Adj x y) (i : Nat) : Adj (stage x i) (stage y i) := by
  obtain ⟨⟨k,p⟩,⟨l,q⟩,a⟩ := e
  exact ⟨⟨k,shift p _⟩,⟨l,shift q _⟩,Ray.tracks a i⟩

theorem inside (r : G.Red x y) : ∃ n, y ∈ ball G x n := by
  induction r with
  | nil => exact ⟨0,.head _⟩
  | cons e _ ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n+1,firstStep G h e⟩

theorem project (r : y ∈ ball G x k) (h : Repeats x) :
    ∃ n, ∀ i, n ≤ i → Short k (stage x i) (stage y i) := by
  induction k generalizing y with
  | zero =>
    have e : y = x := List.mem_singleton.mp r
    subst y
    exact ⟨0,fun _ _ => .nil _ _⟩
  | succ k ih =>
    rcases List.mem_append.mp r with a|a
    · obtain ⟨n,f⟩ := ih a
      exact ⟨n,fun i l => (f i l).weaken (Nat.le_succ _)⟩
    obtain ⟨b,m,e⟩ := List.mem_flatMap.mp a
    have t := transfer (down G (Protect.red G m)) h
    obtain ⟨u,f⟩ := eventual t
    obtain ⟨v,g⟩ := eventual (transfer (down G (.one e)) t)
    obtain ⟨w,s⟩ := ih m
    exact ⟨u+v+w,fun i l =>
      (s i (by omega)).snoc ⟨f i (by omega),g i (by omega),
        Ray.tracks (step_imp_par (Ray.single e)) i⟩⟩

theorem back (r : Period x k) (n) : stage x (n*(k+1)) = x := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih => rw [Nat.succ_mul,cycle r,ih]

theorem bounded (a : Periodic x) (b : Periodic y) (m : y ∈ ball G x n) : Short n x y := by
  obtain ⟨n,s⟩ := Phase.project m a.repeats
  obtain ⟨k,u⟩ := a
  obtain ⟨l,v⟩ := b
  have h (a b : Nat) : a ≤ a*(b+1) := by rw [Nat.mul_succ]; omega
  have p := s (n*(l+1)*(k+1)) (Nat.le_trans (h n l) (h _ k))
  rw [back u, Nat.mul_right_comm,back v] at p
  exact p

theorem exactPath (a : Periodic x) (b : Periodic y) (c : Same G x y) : Path Adj x y := by
  obtain ⟨_,m⟩ := inside (reaches G b.recurs c)
  exact (bounded a b m).path

theorem red (p : Path Adj x y) : G.Red x y := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih => exact (toPath (par_imp_multi h.2.2)).trans ih

theorem iffPath (a : Periodic x) (b : Periodic y) :
    Converts x y ↔ Path Adj x y := by
  constructor
  · intro h
    obtain ⟨w,u,v⟩ := Enumeration.joined h
    exact exactPath a b ⟨w,toPath u,toPath v⟩
  exact fun p => Enumeration.converted (ofPath (red p))

end FrontierResearch.Phase
