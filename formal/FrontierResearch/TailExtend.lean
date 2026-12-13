import FrontierResearch.TailMove

/-! Existence of a finite extension. The case split on recurrence
is in the proof only. The search checks neither branch condition. -/
namespace FrontierResearch.Tail
open Beta Cofinal Protect DirectedReturn Escape
variable (h : Guide) {x y z : Tm} {p : Table Tm}

theorem many (agree : Agrees h) (g : Good h p) (xz : Same G x z) (r : Recurrent G z) (l : List Tm) :
    ∃ w, Same G x w ∧ Recurrent G w ∧ ∀ u ∈ l, Same G x u → Route p u w := by
  induction l with
  | nil => exact ⟨z,xz,r,by simp⟩
  | cons u l ih =>
    obtain ⟨w,xw,rw',paths⟩ := ih
    by_cases a : Same G x u
    · obtain ⟨t,ut,wt⟩ := converge h g (meetClass h agree rw'
        (tr G (sym G xw) a) (refl G w))
      have wt' : G.Red w t := wt.map fun _ _ e => e.1
      refine ⟨t,tr G xw (down G wt'),hereditary G rw' wt',?_⟩
      intro i m s
      rcases List.mem_cons.mp m with rfl|e
      · exact ut
      exact (paths i e s).trans wt
    exact ⟨w,xw,rw',fun i m s => paths i ((List.mem_cons.mp m).resolve_left
      fun e => a (e ▸ s)) s⟩

theorem recurrentCase (agree : Agrees h) (v : G.Valid p) (s : G.Safe p) (g : Good h p)
    (xy : Same G x y) (xz : Same G x z) (r : Recurrent G z) : Solved h p x y := by
  obtain ⟨w,_,rw',paths⟩ := many h agree g xz r (x :: y :: p.map Prod.fst)
  have after (n : Nat) : ∃ k q, n ≤ k ∧ Hub p q x y (atN h w k) := by
    obtain ⟨k,nk,m⟩ := more h g w (n+1)
    obtain ⟨q,a⟩ := gather v (fun u j e => (paths u j e).trans (m 0 (by omega))) xy
    exact ⟨k,q,by omega,a⟩
  by_cases per : ∃ i, Periodic h (atN h w i)
  · obtain ⟨i,t⟩ := per
    obtain ⟨k,q,ik,a⟩ := after i
    apply cycle h agree g s a (hereditary G rw' (redAt h w k))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ik
    rw [add]; exact shift h j t
  have u : Simple h w := fun i e => per ⟨i,e⟩
  obtain ⟨n,free⟩ := avoidList h u (x :: p.map Prod.fst)
  obtain ⟨k,q,nk,a⟩ := after n
  apply openTail h agree g s a (hereditary G rw' (redAt h w k)) (simpleTail h u k)
  · intro j t m
    rw [← add] at m
    exact free (k+j) (by omega) (.tail _ (List.mem_map.mpr ⟨(_,t),m,rfl⟩))
  intro j
  rw [← add]
  exact fun e => free (k+j) (by omega) (List.mem_cons.mpr (.inl e))

theorem extend (agree : Agrees h) (v : G.Valid p) (s : G.Safe p) (g : Good h p)
    (xy : Same G x y) : Solved h p x y := by
  by_cases hit : ∃ z, Same G x z ∧ Recurrent G z
  · obtain ⟨z,xz,r⟩ := hit
    exact recurrentCase h agree v s g xy xz r
  have away {u} (e : Same G x u) : Escapes G u := by
    intro t ut
    apply Classical.byContradiction
    intro no
    exact hit ⟨t,tr G e (down G ut),fun z tz =>
      Classical.byContradiction fun k => no ⟨z,tz,k⟩⟩
  have ok : Ready G p x := fun u _ e _ k _ => (hit ⟨u,e,k.1⟩).elim
  obtain ⟨q,z,b,l,_,a,c⟩ := collect G v s ok xy
  refine ⟨q,b,?_,z,a,c⟩
  rintro ⟨u,w⟩ m
  by_cases e : Same G x u
  · exact escapePoint h b.2.2.1 (away e)
  have old : Fixed p u w := Classical.byContradiction fun n => e (l u ⟨w,m,n⟩)
  obtain ⟨k,d⟩ := g (u,w) old
  exact ⟨k,fun i j => outside l
    (fun r => e (tr G r (sym G (down G (redAt h u i))))) (d i j)⟩

end FrontierResearch.Tail
