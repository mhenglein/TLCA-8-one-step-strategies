import FrontierResearch.BlockAccess

/-! A comparison may return a warning on a pair of periodic terms.
It must warn on separate classes. A false alarm only affects the
meeting guarantee on the class where it occurs. -/
namespace FrontierResearch.Block
open Beta Strategy Cofinal Protect Tail DirectedReturn
open Ray (stage Repeats targets develops)
variable {p q : Table Tm} {x y u v w z t : Tm} {k : Nat}

def Periodic (t : Tm) := ∃ k, Period t k
abbrev Warning := Tm → Tm → Prop
def Covers (b : Warning) :=
  ∀ u v, Periodic u → Periodic v → ¬ Same G u v → b u v

def Flag (b : Warning) (x y : Tm) :=
  ∃ u v, G.Red x u ∧ G.Red y v ∧ Periodic u ∧ Periodic v ∧ b u v

def Camp (p : Table Tm) (u : Tm) :=
  ∃ t k z, Period t k ∧ Path (Fixed p) u z ∧
    ∀ i ∈ List.range (k+1), Path (Fixed p) (stage t i) z

def ReadyAt (b : Warning) (p : Table Tm) (u : Tm) :=
  Strong p u ∨ Flag b u u ∨ Camp p u

def Compatible (b : Warning) (p : Table Tm) (u v : Tm) :=
  Strong p u ∨ Strong p v ∨ Flag b u v ∨ Share (Fixed p) u v

def Sound (b : Warning) (p : Table Tm) :=
  ∀ e ∈ p, ReadyAt b p e.1 ∧ ∀ d ∈ p, Compatible b p e.1 d.1

variable {b : Warning}

theorem Periodic.recurs (a : Periodic t) : Recurrent G t :=
  let ⟨_,h⟩ := a; recurrent h

theorem Periodic.repeats (a : Periodic t) : Repeats t :=
  let ⟨k,e⟩ := a; ⟨0,k,by rw [Nat.zero_add]; exact e⟩

theorem periods (a : Repeats x) : ∃ t, G.Red x t ∧ Periodic t := by
  obtain ⟨t,r,_,e⟩ := Ray.periodicCore a
  exact ⟨_,toPath r,e⟩

theorem transfer (e : Same G x y) (r : Repeats x) : Repeats y :=
  Classical.byContradiction fun h => (Ray.invariant e).mpr h r

theorem Flag.move (a : Flag b u v) (s : Same G x u) (d : Same G y v) : Flag b x y := by
  obtain ⟨j,l,h,g,f,i,k⟩ := a
  exact ⟨j,l,reaches G f.recurs (tr G s (down G h)),reaches G i.recurs (tr G d (down G g)),f,i,k⟩

theorem Flag.repeats (a : Flag b u v) : Repeats u :=
  let ⟨_,_,h,_,r,_⟩ := a; transfer (sym G (down G h)) r.repeats

theorem separate (c : Covers b) (a : Repeats x) (d : Repeats y) (f : ¬ Same G x y) :
    Flag b x y := by
  obtain ⟨u,h,r⟩ := periods a
  obtain ⟨v,i,s⟩ := periods d
  exact ⟨u,v,h,i,r,s,c u v r s fun e => f (tr G (down G h) (tr G e (sym G (down G i))))⟩

theorem Camp.anchor (a : Camp p u) (h : G.Valid p) :
    ∃ t k z, Same G u t ∧ Period t k ∧ Route p u z ∧ ∀ i, Route p (stage t i) z := by
  obtain ⟨t,k,z,r,s,f⟩ := a
  have g (i) : Route p (stage t i) z := by
    obtain ⟨j,m,q⟩ := hit r i
    rw [q]
    exact (f _ m).map h
  exact ⟨t,k,z,⟨z,s.map fun _ _ e => (h _ _ e).1,(g 0).map fun _ _ e => e.1⟩,r,s.map h,g⟩

theorem ReadyAt.split (a : ReadyAt b p u) (h : G.Valid p) : Repeats u ∨ Strong p u := by
  rcases a with e|e|e
  · exact .inr e
  · exact .inl e.repeats
  obtain ⟨t,k,_,s,r,_⟩ := e.anchor h
  exact .inl (transfer (sym G s) (Periodic.repeats ⟨k,r⟩))

theorem Sound.good (a : Sound b p) (h : G.Valid p) : Ray.Good p := by
  intro e m
  exact ((a e m).1.split h).imp_right Strong.demand

end FrontierResearch.Block
