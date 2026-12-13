import FrontierResearch.TailOrbit

/-! With a non-repeating orbit, move the common end past all the
temporary keys. A route that crosses the chosen tail is harmless. -/
namespace FrontierResearch.Tail
open Beta Cofinal Protect DirectedReturn
variable (h : Guide) {x y z : Tm} {p q : Table Tm}

def Solved (p : Table Tm) (x y : Tm) :=
  ∃ q, (p ⊆ q ∧ G.Valid q ∧ G.Safe q ∧ G.Done q x) ∧ Good h q ∧
    ∃ z, Path (Fixed q) x z ∧ Path (Fixed q) y z

theorem Hub.dev (a : Hub p q x y z) (r : Recurrent G z) : G.Red (G.dev x) z :=
  reaches G r (tr G (sym G (down G (G.develops x))) a.same)

theorem cycle (agree : Agrees h) (g : Good h p) (s : G.Safe p) (a : Hub p q x y z)
    (r : Recurrent G z) (per : Periodic h z) : Solved h p x y := by
  obtain ⟨k,b,l,c,i,j⟩ := finish G a.sub a.valid (a.safe s r) a.near a.all
    a.first a.second (a.dev r)
  have e : Hub p k x y z := ⟨b.1,b.2.1,l,c,i,j⟩
  exact ⟨k,b,e.good h g (cycleTarget h agree k a.same r per),z,i,j⟩

theorem advance (a : Hub p q x y z) (u : Simple h z)
    (fr : ∀ i, Free p (atN h z i)) (n : Nat) :
    ∃ k, Hub p k x y (atN h z n) ∧ ∀ i j, Fixed k i j → Fixed q i j ∨ j = h.f i := by
  induction n with
  | zero => exact ⟨q,a,fun _ _ m => .inl m⟩
  | succ n ih =>
    obtain ⟨k,b,m⟩ := ih
    obtain ⟨l,c,e⟩ := b.push (fr n) (moves h u n)
    refine ⟨l,c,fun i j d => ?_⟩
    rcases e i j d with r|⟨rfl,rfl⟩
    · exact m _ _ r
    exact .inr rfl

theorem openTail (agree : Agrees h) (g : Good h p) (s : G.Safe p) (a : Hub p q x y z)
    (r : Recurrent G z) (u : Simple h z) (fr : ∀ i, Free p (atN h z i))
    (ne : ∀ i, atN h z i ≠ x) : Solved h p x y := by
  obtain ⟨n,m⟩ := avoidList h u (q.map Prod.fst)
  obtain ⟨k,b,e⟩ := advance h a u fr n
  let w := atN h z n
  have rw' : Recurrent G w := hereditary G r (redAt h z n)
  have run (i) : Route k w (atN h w i) := by
    induction i with
    | zero => exact .nil _
    | succ i ih =>
      refine ih.trans (.one ⟨moves h (simpleTail h u n) i,fun j d => ?_⟩)
      refine (e _ _ d).resolve_left fun c => m (n+i) (by omega) ?_
      rw [add]
      exact List.mem_map.mpr ⟨(_,j),c,rfl⟩
  have tgt : Target h k x w := by
    intro v xv
    obtain ⟨i,j,eq⟩ := meetClass h agree rw' (refl G w) (tr G (sym G b.same) xv)
    refine ⟨j,?_⟩
    change Route k w (h.f (System.iterate h.f v j))
    rw [← eq]
    exact run (i+1)
  have set : ∃ j, Fixed k x j := by
    have d : x ≠ w := Ne.symm (ne n)
    have path : Path (Fixed k) x w := b.first
    generalize w = v at d path
    cases path with
    | nil => exact (d rfl).elim
    | cons j _ => exact ⟨_,j⟩
  exact ⟨k,⟨b.sub,b.valid,b.safe s rw',.inr set,w,b.first,b.dev rw'⟩,
    b.good h g tgt,w,b.first,b.second⟩

end FrontierResearch.Tail
