import FrontierResearch.TailGuide

/-! A finite certificate for jumping over a stretch of the guide orbit.
It protects every intermediate start, not just the two ends. -/
namespace FrontierResearch.Tail
open Beta Cofinal Protect Escape
variable (h : Guide) {x y t : Tm} {p : Table Tm}

abbrev Route (p : Table Tm) := Path (G.Allows p)
def Checkpoint (p : Table Tm) (x : Tm) (k : Nat) :=
  ∀ i, i < k → Route p (atN h x i) (atN h x k)
def Good (p : Table Tm) :=
  ∀ e ∈ p, ∃ k, Checkpoint h p e.1 (k+1)

theorem walk (free : Free p x) : Route p x (h.f x) := by
  rcases follow h x with ⟨_,e⟩|e
  · rw [e]; exact .nil _
  exact .one ⟨e,fun z a => (free z a).elim⟩

theorem more (g : Good h p) (x : Tm) (n : Nat) :
    ∃ k, n ≤ k ∧ Checkpoint h p x k := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,by intro i hi; omega⟩
  | succ n ih =>
    obtain ⟨k,nk,r⟩ := ih
    have start (u) : ∃ l, Checkpoint h p u (l+1) := by
      by_cases a : ∃ v, Fixed p u v
      · obtain ⟨v,e⟩ := a
        exact g (u,v) e
      refine ⟨0,fun i j => ?_⟩
      obtain rfl : i = 0 := by omega
      exact walk h fun _ m => a ⟨_,m⟩
    obtain ⟨l,j⟩ := start (atN h x k)
    refine ⟨k+(l+1),by omega,fun i hi => ?_⟩
    rw [add]
    by_cases a : i < k
    · exact (r i a).trans (j 0 (by omega))
    rw [show i = k+(i-k) by omega,add]
    exact j (i-k) (by omega)

theorem converge (g : Good h p) (e : Strict.Intersect h.f x y) :
    Share (G.Allows p) x y := by
  obtain ⟨m,n,j⟩ := e
  obtain ⟨a,ma,ra⟩ := more h g x (m+1)
  obtain ⟨b,nb,rb⟩ := more h g y (n+(a-m)+1)
  have eq : atN h x a = atN h y (n+(a-m)) := by
    rw [add,← (show atN h x m = atN h y n from j),← add,show m+(a-m) = a by omega]
  exact ⟨_,(ra 0 (by omega)).trans (eq.symm ▸ rb (n+(a-m)) (by omega)),rb 0 (by omega)⟩

theorem freeRed (free : ∀ a b, Fixed p a b → ¬ G.Red t a) (tx : G.Red t x)
    (e : G.Red x y) : Route p x y := by
  induction e with
  | nil => exact .nil _
  | cons k _ ih =>
    exact .cons ⟨k,fun v m => (free _ v m tx).elim⟩ (ih (tx.trans (.one k)))

/-- If the class escapes, safety alone gives checkpoints on every
cofinal guide, even if distinct guide orbits never intersect. -/
theorem escapePoint (s : G.Safe p) (away : Escapes G x) :
    ∃ k, Checkpoint h p x (k+1) := by
  obtain ⟨t,xt,free⟩ := avoid G p away (.nil _)
  obtain ⟨l,tl⟩ := cofinal h xt
  have long {i j} (u : l ≤ i) (v : i ≤ j) :
      Route p (atN h x i) (atN h x j) :=
    freeRed free (tl.trans (later h u)) (later h v)
  have one (i : Nat) : ∃ j, l ≤ j ∧ Route p (atN h x i) (atN h x j) := by
    obtain ⟨w,r,t'⟩ := G.relative (G.reachDev s) (later h (x := x) (Nat.le_max_left i l))
    have tw := (tl.trans (later h (Nat.le_max_right i l))).trans t'
    obtain ⟨j,wj⟩ := cofinal h (xt.trans tw)
    exact ⟨max l j,Nat.le_max_left _ _,
      r.trans (freeRed free tw (wj.trans (later h (Nat.le_max_right _ _))))⟩
  have many (n : Nat) : ∃ k, l ≤ k ∧ ∀ i, i < n → Route p (atN h x i) (atN h x k) := by
    induction n with
    | zero => exact ⟨l,Nat.le_refl _,fun i m => (Nat.not_lt_zero i m).elim⟩
    | succ n ih =>
      obtain ⟨k,lk,u⟩ := ih
      obtain ⟨j,lj,v⟩ := one n
      refine ⟨max k j,by omega,fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with a|rfl
      · exact (u _ a).trans (long lk (Nat.le_max_left _ _))
      exact v.trans (long lj (Nat.le_max_right _ _))
  obtain ⟨k,lk,u⟩ := many l
  refine ⟨k,fun i hi => ?_⟩
  by_cases e : i < l
  · exact (u i e).trans (long lk (Nat.le_succ _))
  exact long (by omega) (by omega)

end FrontierResearch.Tail
