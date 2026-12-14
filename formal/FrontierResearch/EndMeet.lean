import FrontierResearch.EndAccess

/-! Two uses of the access lemma. Every periodic point shares a
destination with the start. Only finitely many may be unreachable. -/
namespace FrontierResearch.Ends
open Beta Strategy Cofinal Protect Tail Block
open Ray (stage targets Repeats develops)

variable {p q : Table Tm} {x y z u v w t : Tm} {n k : Nat}

def Almost (P : Tm → Prop) := ∃ l : List Tm, ∀ t, t ∉ l → P t

theorem Almost.all {α : Type} {l : List α} {P : α → Tm → Prop}
    (h : ∀ a ∈ l, Almost (P a)) : Almost (fun t => ∀ a ∈ l, P a t) := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons a l ih =>
    obtain ⟨u,f⟩ := h a (.head _)
    obtain ⟨v,g⟩ := ih (fun b m => h b (.tail _ m))
    refine ⟨u ++ v,fun t e b m => ?_⟩
    rcases List.mem_cons.mp m with rfl|i
    · exact f t (fun j => e (List.mem_append.mpr (.inl j)))
    exact g t (fun j => e (List.mem_append.mpr (.inr j))) b i

theorem Almost.imp {P Q : Tm → Prop} (h : Almost P) (f : ∀ z, P z → Q z) : Almost Q :=
  let ⟨l,g⟩ := h; ⟨l,fun z e => f z (g z e)⟩

theorem exceptions {P : Tm → Prop} (b : Window p u n P) :
    Almost (fun z => Window p u n (· ≠ z)) := by
  apply Almost.all (P := fun t z => t ≠ z ∧ ∀ v ∈ targets t, Jump p u n (· ≠ z) v)
  intro t m
  have jumps : Almost (fun z => ∀ v ∈ targets t, Jump p u n (· ≠ z) v) := by
    apply Almost.all (P := fun v z => Jump p u n (· ≠ z) v)
    intro v e
    obtain ⟨k,_,r⟩ := (b _ m).2 v e
    exact ⟨(List.range k).map (stage v),fun _ hz =>
      ⟨k,fun i j h => hz (List.mem_map.mpr ⟨i,j,h⟩),r⟩⟩
  obtain ⟨l,f⟩ := jumps
  exact ⟨t :: l,fun z h => ⟨fun r => h (List.mem_cons.mpr (.inl r.symm)),
    f z (fun j => h (.tail _ j))⟩⟩

theorem cofinite (a : Ready p) :
    Almost (fun z => ∀ x, Same G x z → Periodic z → Route p x z) := by
  have c : Almost (fun z => ∀ e ∈ p, ∃ n, Window p e.1 n (· ≠ z)) := by
    apply Almost.all (P := fun (e : Tm × Tm) z => ∃ n, Window p e.1 n (· ≠ z))
    intro e m
    obtain ⟨n,b⟩ := (a _ m).2
    exact (exceptions b).imp fun _ h => ⟨n,h⟩
  exact c.imp fun _ h _ e d =>
    (access (fun u v _ k => h (u,v) k) e d).resolve_left (fun g => g rfl)

/-- Only certificates at keys reachable from this start enter the proof. -/
def Clear (p : Table Tm) (x : Tm) :=
  ∀ u v, Route p x u → Fixed p u v → Key p u

theorem Clear.sharing (a : Clear p x) (e : Same G x z) (d : Periodic z) :
    Share (G.Allows p) x z := by
  have c : CoversFrom p x (Share (G.Allows p) x) := by
    intro u v r h
    obtain ⟨n,b⟩ := (a u v r h).2
    have f {t} (s : Share (G.Allows p) u t) : Share (G.Allows p) x t :=
      let ⟨w,j,k⟩ := s; ⟨w,r.trans j,k⟩
    refine ⟨n,fun t m => ⟨f (b _ m).1,fun w l => ?_⟩⟩
    obtain ⟨k,g,wk⟩ := (b _ m).2 _ l
    exact ⟨k,fun i hi => f (g _ hi),wk⟩
  exact (access c e d).elim id fun r => ⟨z,r,.nil _⟩

theorem sharing (a : Ready p) (e : Same G x z) (d : Periodic z) :
    Share (G.Allows p) x z :=
  Clear.sharing (fun u v _ h => a (u,v) h) e d

theorem Ready.good (a : Ready p) : Ray.Good p := by
  rintro ⟨u,v⟩ m
  rcases (a _ m).1 with b|⟨t,h,r⟩
  · exact .inr b
  exact .inl (transfer (sym G (down G (r.map fun _ _ k => k.1))) h.repeats)

theorem Clear.anchor (a : Clear p x) (d : Repeats x) : ∃ t, Periodic t ∧ Route p x t := by
  by_cases h : ∃ t, Periodic t ∧ Route p x t
  · exact h
  have jump {t} (r : Route p x t) : ∃ n, Route p x (stage (star t) n) := by
    suffices ∀ u v, Route p x u → Ray.Segment (star t) u v → v = star t →
        ∃ n, Route p x (stage (star t) n) from
      this _ _ r (Ray.serialize (par_star (par_refl t))) rfl
    intro u v j b
    induction b with
    | nil => rintro rfl; exact ⟨0,j⟩
    | @cons u v _ e _ ih =>
      intro eq
      by_cases l : ∃ w, Fixed p u w
      · obtain ⟨w,k⟩ := l
        rcases (a u w j k).1 with b|⟨z,dz,zr⟩
        · obtain ⟨i,s⟩ := b _ (Ray.finite e.2)
          exact ⟨i,j.trans s⟩
        exact (h ⟨z,dz,j.trans zr⟩).elim
      exact ih (j.trans (.one ⟨e.1,fun _ k => (l ⟨_,k⟩).elim⟩)) eq
  obtain ⟨n,f⟩ := Phase.eventual d
  have l : ∃ i, n ≤ i ∧ Route p x (stage x i) := by
    clear f
    induction n with
    | zero => exact ⟨0,by omega,.nil _⟩
    | succ n ih =>
      obtain ⟨i,m,j⟩ := ih
      obtain ⟨k,s⟩ := jump j
      exact ⟨i+1+k,by omega,by rw [Ray.add x (i+1)]; exact s⟩
  obtain ⟨i,m,r⟩ := l
  exact ⟨_,f _ m,r⟩

theorem anchor (a : Ready p) (d : Repeats x) : ∃ t, Periodic t ∧ Route p x t :=
  Clear.anchor (fun u v _ h => a (u,v) h) d

theorem meet (a : Ready p) (e : Same G x y) : Share (G.Allows p) x y := by
  by_cases d : Repeats x
  · obtain ⟨t,b,r⟩ := anchor a d
    obtain ⟨z,s,h⟩ := sharing a (tr G (sym G e) (down G (r.map fun _ _ k => k.1))) b
    exact ⟨z,r.trans h,s⟩
  obtain ⟨i,f⟩ := Ray.allLate a.good d e
  obtain ⟨j,g⟩ := Ray.allLate a.good ((Ray.invariant e).mp d) (refl G _)
  exact ⟨_,f (i+j) (by omega),g _ (by omega)⟩

end FrontierResearch.Ends
