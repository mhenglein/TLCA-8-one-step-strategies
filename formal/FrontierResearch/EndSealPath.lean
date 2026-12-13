import FrontierResearch.EndSeal

/-! Reading through a marker. A contraction in the image either leaves
the term unchanged or lifts to one contraction at the same position.
Complete development commutes with both kinds of filling below. -/
namespace FrontierResearch.Ends.Seal
open Beta Tm Strategy Cofinal Protect Block Diagonal
open Tail (G)
open Ray (stage develops)
open Root (Member)
variable {x y u v t a b r m : Tm} {k i j : Nat} {l : List Tm}

def Passive (r : Tm) := Inert r ∨ ∃ j, r = var j

theorem Passive.next (h : Passive r) : Passive (shift 1 r) := by
  rcases h with h|⟨i,rfl⟩
  · rw [Numerals.shift_closed h.closed]; exact .inl h
  exact .inr ⟨i+1,rfl⟩

theorem Passive.value (h : Passive r) (k i) :
    star (put k r i) = put k r i ∧ ∀ b, put k r i ≠ lam b := by
  unfold put
  split
  · rcases h with h|⟨i,rfl⟩
    · exact ⟨h.fixed,h.head⟩
    exact ⟨rfl,fun _ e => by cases e⟩
  exact ⟨rfl,fun _ e => by cases e⟩

theorem nonHead (h : ∀ b, x ≠ lam b) (a) : star (app x a) = app (star x) (star a) := by
  cases x with
  | lam b => exact (h b rfl).elim
  | var | app => rfl

theorem commute (h : Passive r) (k x) : star (fill k r x) = fill k r (star x) := by
  induction x generalizing r k with
  | var i => exact (h.value _ _).1
  | lam b ih =>
    simp only [fill,subst,binder,star]
    exact congrArg lam (ih h.next _)
  | app f a ih jh =>
    change star (app (fill k r f) (fill k r a)) = _
    cases f with
    | var i =>
      rw [nonHead (x := fill k r (var i)) (h.value k i).2,ih h,jh h]
      rfl
    | app f g =>
      rw [nonHead (fun _ e => by cases e),ih h,jh h]
      rfl
    | lam b =>
      have q := ih h k
      simp only [fill,subst,star] at q
      rw [fill,subst,star,star,Tm.lam.inj q,jh h,fill,subBeta]

theorem iter (h : Passive r) (k x n) : stage (fill k r x) n = fill k r (stage x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change star (stage (fill k r x) n) = fill k r (star (stage x n))
    rw [ih,commute h]

theorem exposes (h : Inert m) (e : fill k m x = lam b) :
    ∃ a, x = lam a ∧ b = subst (up (put k m)) a := by
  cases x with
  | var i => exact ((Passive.value (.inl h) k i).2 b e).elim
  | app => cases e
  | lam a => exact ⟨_,rfl,(Tm.lam.inj e).symm⟩

theorem liftStep (h : Inert m) (e : Step (fill k m x) y) :
    y = fill k m x ∨ ∃ t, Step x t ∧ y = fill k m t := by
  induction x generalizing k y with
  | var i =>
    left
    by_cases d : i = k
    · rw [fill,subst,put,if_pos d] at e ⊢
      exact h.still _ e
    rw [fill,subst,put,if_neg d] at e
    cases e
  | lam b ih =>
    rw [binds h] at e ⊢
    cases e with
    | lam e =>
      rcases ih e with rfl|⟨t,d,rfl⟩
      · exact .inl rfl
      exact .inr ⟨_,.lam d,(binds h _ _).symm⟩
  | app f a ih jh =>
    change Step (app (fill k m f) (fill k m a)) y at e
    generalize c : fill k m f = g at e
    cases e with
    | root =>
      obtain ⟨b,rfl,rfl⟩ := exposes h c
      exact .inr ⟨_,.root _ _,(subBeta _ _ _).symm⟩
    | appLeft e =>
      subst g
      rcases ih e with rfl|⟨t,d,rfl⟩
      · exact .inl rfl
      exact .inr ⟨_,.appLeft d,rfl⟩
    | appRight e =>
      subst g
      rcases jh e with rfl|⟨t,d,rfl⟩
      · exact .inl rfl
      exact .inr ⟨_,.appRight d,rfl⟩

theorem liftAvoid (h : Inert m) (p : Avoid (l.map (fill k m)) (fill k m x) y) :
    ∃ t, Avoid l x t ∧ y = fill k m t := by
  apply p.snocInd (motive := fun y => ∃ t, Avoid l x t ∧ y = fill k m t) ⟨x,.nil _,rfl⟩
  rintro _ _ _ ⟨u,r,rfl⟩ ⟨e,d⟩
  rcases liftStep h (Ray.single e) with f|⟨t,s,a⟩
  · exact ⟨u,r,f⟩
  exact ⟨t,r.trans (.one ⟨Ray.edge s,fun i => d (List.mem_map.mpr ⟨_,i,rfl⟩)⟩),a⟩

theorem liftPath (h : Inert m) (p : G.Red (fill k m x) y) :
    ∃ t, G.Red x t ∧ y = fill k m t := by
  obtain ⟨t,r,e⟩ := liftAvoid (l := []) h (k := k) (x := x)
    (p.map fun _ _ e => ⟨e,List.not_mem_nil⟩)
  exact ⟨t,r.map (fun _ _ s => s.1),e⟩

end FrontierResearch.Ends.Seal
