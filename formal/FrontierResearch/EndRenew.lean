import FrontierResearch.EndAvoid

/-! Sufficient conditions for recovering the finite certificates. -/
namespace FrontierResearch.Ends
open Beta Strategy Cofinal Protect Tail Block
open Ray (stage targets Repeats develops)

variable {p q : Table Tm} {x y z u v w t : Tm} {n k : Nat}
open DirectedReturn

theorem renew (a : Anchor p u) (s : ∀ t, Same G u t → Share (G.Allows p) u t)
    (f : ∀ v, Same G u v → ∃ i, stage v i ∈ ball G u n ∨ Route p u (stage v i)) :
    Key p u := by
  refine ⟨a,n,fun t m => ?_⟩
  have h := down G (red G m)
  refine ⟨s _ h,fun v d => ?_⟩
  have e := tr G h (down G (red G d))
  obtain ⟨i,r⟩ := f _ e
  exact ⟨i,fun j _ => s _ (tr G e (down G (develops _ j))),r⟩

theorem fresh (g : Ray.Good p) (m : Fixed p u v) (a : Ray.Fresh u) : Key p u := by
  apply renew (n := 0) (.inl ((g (u,v) m).resolve_left a))
  · intro t e
    obtain ⟨i,f⟩ := Ray.allLate g a e
    obtain ⟨j,h⟩ := Ray.allLate g ((Ray.invariant e).mp a) (refl G _)
    exact ⟨_,f (i+j) (by omega),h _ (by omega)⟩
  intro t e
  obtain ⟨i,f⟩ := Ray.allLate g a e
  exact ⟨i,.inr (f _ (Nat.le_refl _))⟩

theorem radius (u : Tm) (l : List Tm) :
    ∃ n, ∀ t ∈ l, Same G u t → Periodic t → t ∈ ball G u n := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons v l ih =>
    obtain ⟨n,h⟩ := ih
    by_cases d : Same G u v ∧ Periodic v
    · obtain ⟨k,m⟩ := Phase.inside (reaches G d.2.recurs d.1)
      refine ⟨n+k,fun t b e a => ?_⟩
      rcases List.mem_cons.mp b with rfl|j
      · exact grow G (by omega) m
      exact grow G (by omega) (h t j e a)
    exact ⟨n,fun t b e a => h t ((List.mem_cons.mp b).resolve_left
      fun eq => d (eq ▸ And.intro e a)) e a⟩

theorem repeating (d : Repeats u) (a : Anchor p u)
    (s : ∀ t, Same G u t → Share (G.Allows p) u t) (r : Most u (Route p u)) :
    Key p u := by
  obtain ⟨l,h⟩ := r
  obtain ⟨n,b⟩ := radius u l
  apply renew (n := n) a s
  intro v e
  obtain ⟨i,f⟩ := Phase.eventual (transfer e d)
  have g := tr G e (down G (develops v i))
  exact ⟨i,Classical.or_iff_not_imp_left.mpr fun m =>
    h _ (fun j => m (b _ j g (f _ (Nat.le_refl _)))) g (f _ (Nat.le_refl _))⟩

theorem collect (h : Hub p q x y w) (r : Recurrent G w) (e : Same G x t) : Route q t w := by
  have s := reaches G r (tr G (sym G e) h.same)
  suffices ∀ u v, G.Red u v → v = w → Same G x u → Route q u w from this _ _ s rfl e
  intro u v m
  induction m with
  | nil => rintro rfl _; exact .nil _
  | @cons i j _ b _ ih =>
    intro eq a
    by_cases k : ∃ z, Fixed q i z
    · obtain ⟨z,l⟩ := k
      exact (h.all _ _ l a).map h.valid
    exact .cons ⟨b,fun _ l => (k ⟨_,l⟩).elim⟩ (ih eq (tr G a (down G (.one b))))

theorem collected (h : Hub p q x y w) (r : Recurrent G w)
    (f : ∃ z, Periodic z ∧ Route q w z) (m : Most x (Route q w)) (e : Same G x u) :
    Key q u := by
  obtain ⟨z,d,b⟩ := f
  have uw := collect h r e
  have uz := uw.trans b
  have a := transfer (sym G (down G (uz.map fun _ _ k => k.1))) d.repeats
  apply repeating a (.inr ⟨z,d,uz⟩)
  · exact fun t i => ⟨w,uw,collect h r (tr G e i)⟩
  exact Almost.imp m fun _ g i j => uw.trans (g (tr G e i) j)

theorem keep (a : Key p u) (l : Local G p q x) (e : ¬ Same G x u) : Key q u := by
  obtain ⟨b,n,f⟩ := a
  have s {t} (j : Same G u t) (r : Share (G.Allows p) u t) : Share (G.Allows q) u t :=
    let ⟨w,k,h⟩ := r; ⟨w,outside l e k,outside l (fun i => e (tr G i (sym G j))) h⟩
  constructor
  · rcases b with d|⟨t,j,k⟩
    · left
      intro v m
      obtain ⟨i,k⟩ := d _ m
      exact ⟨i,outside l e k⟩
    exact .inr ⟨t,j,outside l e k⟩
  refine ⟨n,fun t m => ?_⟩
  have h := down G (red G m)
  refine ⟨s h (f _ m).1,fun v d => ?_⟩
  obtain ⟨k,g,r⟩ := (f _ m).2 _ d
  have i := tr G h (down G (red G d))
  exact ⟨k,fun j a => s (tr G i (down G (develops _ j))) (g _ a),r.imp_right (outside l e)⟩

theorem localize (a : Ready p) (l : Local G p q x)
    (s : ∀ u v, Fixed q u v → Same G x u → Key q u) : Ready q := by
  rintro ⟨u,v⟩ k
  by_cases e : Same G x u
  · exact s _ _ k e
  exact keep (a (u,v) (oldKey l e k)) l e

end FrontierResearch.Ends
