import FrontierResearch.OriginPalette

/-! The full family of constructor-survival tests loses the
bracketing of a closed normal argument. Attach it to an untagged
recurrent fork, so the failure also occurs inside the hard case. -/
namespace FrontierResearch.Origin
open Term Block
open Beta (Tm Multi Step star)
open Diagonal (Closed ClosedAt)
open DirectedBeta (RecurrentTerm)
variable {a b x y : Term} {l : List Nat} {L : List Mark}

def left (i j k) := lam i (app j (app k (var 0) (var 0)) (var 0))
def right (i j k) := lam i (app j (var 0) (app k (var 0) (var 0)))

def A := raw (left 0 0 0)
def B := raw (right 0 0 0)
def X := Tm.app centre A
def Y := Tm.app centre B

theorem splitApp {t u} (h : raw x = Tm.app t u) :
    ∃ r f a, x = app r f a ∧ raw f = t ∧ raw a = u := by
  cases x <;> simp_all [raw]
  exact ⟨_,_,_,⟨rfl,rfl,rfl⟩,h⟩

theorem splitLam {t} (h : raw x = Tm.lam t) :
    ∃ r b, x = lam r b ∧ raw b = t := by
  cases x <;> simp_all [raw]
  exact ⟨_,_,⟨rfl,rfl⟩,h⟩

theorem splitVar (h : raw x = Tm.var 0) : x = var 0 := by
  cases x <;> simp_all [raw]

theorem splitLeft (e : raw a = A) : ∃ i j k, a = left i j k := by
  obtain ⟨i,b,rfl,g⟩ := splitLam e
  obtain ⟨j,f,x,rfl,h,q⟩ := splitApp g
  obtain ⟨k,u,v,rfl,p,r⟩ := splitApp h
  rw [splitVar p,splitVar r,splitVar q]
  exact ⟨i,j,k,rfl⟩

theorem splitRight (e : raw a = B) : ∃ i j k, a = right i j k := by
  obtain ⟨i,b,rfl,g⟩ := splitLam e
  obtain ⟨j,x,f,rfl,q,h⟩ := splitApp g
  obtain ⟨k,u,v,rfl,p,r⟩ := splitApp h
  rw [splitVar p,splitVar r,splitVar q]
  exact ⟨i,j,k,rfl⟩

theorem sameRun {f : Term} (e : raw f = centre) (i j k r n : Nat) :
    marks (run (app r f (left i j k)) n) = marks (run (app r f (right i j k)) n) := by
  induction n generalizing f with
  | zero => simp [run,Cofinal.System.iterate,marks,left,right]
  | succ n ih =>
    have t : raw (dev f) = centre := by rw [rawDev,e]; rfl
    have next (a : Term) : dev (app r f a) = app r (dev f) (dev a) := by
      cases f <;> first | rfl | contradiction
    rw [Nat.add_comm,add,add _ 1]
    change marks (run (dev (app r f (left i j k))) n) =
      marks (run (dev (app r f (right i j k))) n)
    rw [next,next]
    exact ih t

theorem indistinguishable : Keeps l L X ↔ Keeps l L Y := by
  constructor
  · rintro ⟨z,h,m,s⟩
    obtain ⟨r,f,a,rfl,t,u⟩ := splitApp h
    obtain ⟨i,j,k,rfl⟩ := splitLeft u
    refine ⟨app r f (right i j k),by rw [raw,t]; rfl,?_,?_⟩
    · simpa only [Uses,marks,left,right,List.nil_append,List.append_nil] using m
    exact fun n => (sameRun t i j k r n) ▸ s n
  rintro ⟨z,h,m,s⟩
  obtain ⟨r,f,a,rfl,t,u⟩ := splitApp h
  obtain ⟨i,j,k,rfl⟩ := splitRight u
  refine ⟨app r f (left i j k),by rw [raw,t]; rfl,?_,?_⟩
  · simpa only [Uses,marks,left,right,List.nil_append,List.append_nil] using m
  exact fun n => (sameRun t i j k r n).symm ▸ s n

theorem argument {a z : Tm} (n : Beta.steps a = []) (h : Multi (.app centre a) z) :
    ∃ f, z = .app f a ∧ Multi centre f := by
  induction h with
  | refl => exact ⟨_,rfl,.refl _⟩
  | tail _ e ih =>
    obtain ⟨f,rfl,r⟩ := ih
    cases e with
    | appLeft s => exact ⟨_,rfl,.tail r s⟩
    | appRight s =>
      have m := (Beta.mem_steps_iff_step _ _).mpr s
      rw [n] at m
      exact (List.not_mem_nil m).elim
    | root =>
      have c : RecurrentTerm centre := Ray.examplePair.1.2.2.2.1
      obtain ⟨_,e,_⟩ := Diagonal.unLam (c _ r)
      contradiction

theorem separate : ¬ Converts X Y := by
  intro h
  obtain ⟨_,a,b⟩ := Enumeration.joined h
  obtain ⟨_,rfl,_⟩ := argument (a := A) rfl a
  obtain ⟨_,e,_⟩ := argument (a := B) rfl b
  exact (show A ≠ B by decide) (Tm.app.inj e).2

theorem fork (t : Tm) : Proper.Fork (.app centre t) := by
  obtain ⟨x,y,⟨s,h⟩,⟨u,g⟩,i⟩ := Ray.examplePair.1.2.2.2.2.2.1
  exact ⟨_,_,⟨.appLeft s,fun e => h (Tm.app.inj e).1⟩,
    ⟨.appLeft u,fun e => g (Tm.app.inj e).1⟩,fun e => i (Tm.app.inj e).1⟩

theorem limit :
    Proper.Pair X Y ∧ star X = X ∧ star Y = Y ∧
    ¬ Clock.Tagged X ∧ ¬ Clock.Tagged Y ∧ ¬ Converts X Y ∧
    ∀ l L, Keeps l L X ↔ Keeps l L Y := by
  have r : RecurrentTerm X := (DirectedBeta.certificate X).mpr (.refl _)
  have s : RecurrentTerm Y := (DirectedBeta.certificate Y).mpr (.refl _)
  have c : Closed centre := Ray.examplePair.1.2.1
  have a : Closed A := by simp [Closed,ClosedAt,A,left,raw]
  have b : Closed B := by simp [Closed,ClosedAt,B,right,raw]
  exact ⟨⟨⟨c,a⟩,⟨c,b⟩,r,s,fork _,fork _,by decide⟩,rfl,rfl,
    Clock.outside r,Clock.outside s,separate,fun _ _ => indistinguishable⟩

end FrontierResearch.Origin
