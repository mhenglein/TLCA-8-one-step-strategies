import FrontierResearch.PhasePath

/-! A key may declare a finite ball available. For each nearby target
it must exhibit a route or a return to the ball after finitely many
developments. A predicate records every term the certificate skips. -/
namespace FrontierResearch.Ends
open Beta Strategy Cofinal Protect Tail Block
open Ray (stage targets Repeats develops)

variable {p q : Table Tm} {x y z u v w t : Tm} {n k : Nat}
variable {P : Tm → Prop}

def Anchor (p : Table Tm) (u : Tm) :=
  Ray.Demand p u ∨ ∃ w, Periodic w ∧ Route p u w

def Jump (p : Table Tm) (u : Tm) (n : Nat) (P : Tm → Prop) (v : Tm) :=
  ∃ k, (∀ i ∈ List.range k, P (stage v i)) ∧
    (stage v k ∈ ball G u n ∨ Route p u (stage v k))

def Window (p : Table Tm) (u : Tm) (n : Nat) (P : Tm → Prop) :=
  ∀ t ∈ ball G u n, P t ∧ ∀ v ∈ targets t, Jump p u n P v

def Key (p : Table Tm) (u : Tm) :=
  Anchor p u ∧ ∃ n, Window p u n (Share (G.Allows p) u)

def Ready (p : Table Tm) := ∀ e ∈ p, Key p e.1

def CoversFrom (p : Table Tm) (x : Tm) (P : Tm → Prop) :=
  ∀ u v, Route p x u → Fixed p u v → ∃ n, Window p u n P

def Available (p : Table Tm) (x : Tm) (P : Tm → Prop) (t : Tm) :=
  Route p x t ∨ ∃ u n, Route p x u ∧ Window p u n P ∧ t ∈ ball G u n

theorem advance (r : Route p x u) (b : Window p u n P) (m : t ∈ ball G u n)
    (s : Par t v) : ∃ k, (∀ i, i < k → P (stage v i)) ∧ Available p x P (stage v k) := by
  obtain ⟨k,a,c⟩ := (b _ m).2 v (Ray.finite s)
  refine ⟨k,fun i h => a i (List.mem_range.mpr h),?_⟩
  exact c.elim (fun h => .inr ⟨_,_,r,b,h⟩) (fun h => .inl (r.trans h))

theorem follow (c : CoversFrom p x P) (a : Available p x P t) (s : Par t v) :
    ∃ k, (∀ i, i < k → P (stage v i)) ∧ Available p x P (stage v k) := by
  rcases a with r|⟨_,_,r,b,m⟩
  · suffices ∀ u w, Route p x u → Ray.Segment v u w → w = v →
        ∃ k, (∀ i, i < k → P (stage v i)) ∧ Available p x P (stage v k) from
      this t v r (Ray.serialize s) rfl
    intro u w h seg
    induction seg with
    | nil => rintro rfl; exact ⟨0,by simp,.inl h⟩
    | @cons i j _ e _ ih =>
      intro eq
      by_cases l : ∃ w, Fixed p i w
      · obtain ⟨w,d⟩ := l
        obtain ⟨n,b⟩ := c _ _ h d
        exact advance h b (center G _ _) e.2
      exact ih (h.trans (.one ⟨e.1,fun _ d => (l ⟨_,d⟩).elim⟩)) eq
  exact advance r b m s

theorem project (c : CoversFrom p x P) (h : G.Red x y) :
    ∃ i, Available p x P (stage y i) := by
  apply h.snocInd (motive := fun z => ∃ i, Available p x P (stage z i)) ⟨0,.inl (.nil _)⟩
  rintro u v _ ⟨i,a⟩ e
  obtain ⟨k,_,b⟩ := follow c a (Ray.tracks (step_imp_par (Ray.single e)) i)
  exact ⟨i+k,by rw [Ray.add]; exact b⟩

theorem traverse (c : CoversFrom p x P) (a : Available p x P t) (j : Nat) :
    P (stage t j) ∨ Route p x (stage t j) := by
  induction j using Nat.strongRecOn generalizing t with
  | ind j ih =>
    cases j with
    | zero =>
      rcases a with r|⟨_,_,_,b,m⟩
      · exact .inr r
      exact .inl (b _ m).1
    | succ j =>
      obtain ⟨k,f,b⟩ := follow c a (par_star (par_refl _))
      rw [show j+1 = 1+j by omega,Ray.add]
      change P (stage (star t) j) ∨ Route p x (stage (star t) j)
      by_cases l : j < k
      · exact .inl (f j l)
      have e := ih (j-k) (by omega) b
      rwa [← Ray.add,Nat.add_sub_of_le (by omega : k ≤ j)] at e

theorem access (c : CoversFrom p x P) (e : Same G x z) (a : Periodic z) :
    P z ∨ Route p x z := by
  obtain ⟨i,b⟩ := project c (reaches G a.recurs e)
  obtain ⟨k,r⟩ := a
  have h := traverse c b (i*k)
  rwa [← Ray.add,Nat.add_comm,← Nat.mul_succ,Phase.back r] at h

end FrontierResearch.Ends
