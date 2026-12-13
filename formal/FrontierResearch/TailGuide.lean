import FrontierResearch.ProtectBeta

/-! A prospective guide need only synchronize branching points that
are recurrent. It remains cofinal and legal on the entire domain. -/
namespace FrontierResearch.Tail
open Beta Strategy Strict Enumeration DirectedBeta ProtectBeta Cofinal Protect DirectedReturn
open RedirectCore (iterate_add)

abbrev G := betaSystem

def Core := ∃ f, Eff.EffectiveStrategy f ∧ Legal f ∧ Catches f ∧
  ∀ x y, Converts x y → RecurrentTerm x → RecurrentTerm y →
    Branch x → Branch y → Intersect f x y

structure Guide where
  f : Tm → Tm
  legal : Legal f
  catchUp : Catches f

def Agrees (h : Guide) := ∀ x y, Same G x y → Recurrent G x → Recurrent G y →
    Fork G x → Fork G y → Intersect h.f x y

variable (h : Guide) {u v w x y z : Tm} {p : Table Tm}

abbrev atN (x : Tm) (n : Nat) := System.iterate h.f x n

theorem follow (x) : (∀ y, ¬ G.Edge x y) ∧ h.f x = x ∨ G.Edge x (h.f x) := by
  rcases h.legal x with ⟨a,j⟩|a
  · exact .inl ⟨fun y e => a y ((mem_steps_iff_step _ _).mp e),j⟩
  exact .inr ((mem_steps_iff_step _ _).mpr a)

theorem redAt (x i) : G.Red x (atN h x i) :=
  toPath (orbitRed h.legal _ _)

theorem add (x a b) : atN h x (a+b) = atN h (atN h x a) b :=
  iterate_add h.f x a b

theorem later {i j} (k : i ≤ j) : G.Red (atN h x i) (atN h x j) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le k
  rw [add]
  exact redAt _ _ _

theorem cofinal {a b} (e : G.Red a b) : ∃ i, G.Red b (atN h a i) := by
  obtain ⟨i,r⟩ := h.catchUp _ _ (ofPath e)
  exact ⟨_,toPath r⟩

theorem forced (e : G.Red x y) :
    (∃ i, atN h x i = y) ∨ ∃ i, Fork G (atN h x i) := by
  induction e with
  | nil => exact .inl ⟨0,rfl⟩
  | @cons a b _ e _ ih =>
    by_cases k : h.f a = b
    · have eq (n) : atN h a (n+1) = atN h b n := by
        rw [Nat.add_comm,add]; exact congrArg (fun t => atN h t n) k
      rcases ih with ⟨i,u⟩|⟨i,u⟩
      · exact .inl ⟨_,(eq i).trans u⟩
      exact .inr ⟨i+1,(eq i).symm ▸ u⟩
    have f := (follow h a).resolve_left fun j => j.1 _ e
    exact .inr ⟨0,_,_,f,e,k⟩

theorem liftMeeting {i j} (m : Intersect h.f (atN h x i) (atN h y j)) :
    Intersect h.f x y := by
  obtain ⟨a,b,e⟩ := m
  exact ⟨i+a,j+b,(add h x i a).trans (e.trans (add h y j b).symm)⟩

theorem meetCore (agree : Agrees h) (xy : Same G x y) (rx : Recurrent G x) (ry : Recurrent G y) :
    Intersect h.f x y := by
  rcases forced h (reaches G ry xy) with ⟨i,r⟩|⟨i,r⟩
  · exact ⟨i,0,r⟩
  rcases forced h (reaches G rx (sym G xy)) with ⟨j,s⟩|⟨j,s⟩
  · exact ⟨0,j,s.symm⟩
  have a := redAt h x i
  have b := redAt h y j
  exact liftMeeting h (agree _ _ (tr G (sym G (down G a)) (tr G xy (down G b)))
    (hereditary G rx a) (hereditary G ry b) r s)

theorem meetClass (agree : Agrees h) (r : Recurrent G w) (a : Same G w x) (b : Same G w y) :
    Intersect h.f x y := by
  obtain ⟨i,p⟩ := cofinal h (reaches G r (sym G a))
  obtain ⟨j,q⟩ := cofinal h (reaches G r (sym G b))
  exact liftMeeting h (meetCore h agree (G.join p q) (hereditary G r p) (hereditary G r q))

end FrontierResearch.Tail
