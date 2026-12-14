import FrontierResearch.OriginsCover

/-! Retain only origins that serve infinitely many distinct periodic
terms. The omitted finite sets can be chosen before a target is given. -/
namespace FrontierResearch.Origins
open Beta Tm Cofinal Strategy Protect Block Ends Count
open Tail (G)
open Ray (stage develops targets)
open Root (Member)
open LiftHead (Walk Shadow Watched)
open Context (ClearCycle)
variable {x y z u v w a b t f g : Tm} {n m k i j : Nat} {l d : List Tm}

def Active (x : Tm) (d : List Tm) (z : Tm) :=
  ∀ l : List Tm, ∃ t, Member x t ∧ t ∉ l ∧ Round d z t

def Serves (x : Tm) (d : List Tm) (z t : Tm) := Active x d z ∧ Round d z t

theorem remove (x : Tm) (d : List Tm) (z : Tm) :
    Most x (fun t => Round d z t → Active x d z) := by
  by_cases h : Active x d z
  · exact ⟨[],fun _ _ _ _ _ => h⟩
  apply Classical.byContradiction
  intro e
  apply h
  intro l
  apply Classical.byContradiction
  intro a
  exact e ⟨l,fun t i r p w => (a ⟨t,⟨r,p⟩,i,w⟩).elim⟩

theorem activeCover (c : Caught x) (d : List Tm) :
    ∃ s : List Tm, Most x (fun t => ∃ z ∈ s, Serves x d z t) := by
  obtain ⟨s,k,p⟩ := cover c d
  obtain ⟨l,q⟩ := Almost.all (l := s)
    (P := fun z t => Same G x t → Periodic t → Round d z t → Active x d z)
    (fun z _ => remove x d z)
  refine ⟨s,k++l,fun t i e a => ?_⟩
  obtain ⟨z,b,r⟩ := p t (fun f => i (List.mem_append.mpr (.inl f))) e a
  exact ⟨z,b,q t (fun f => i (List.mem_append.mpr (.inr f))) z b e a r,r⟩

theorem any (c : Caught x) (h : Infinite x) (d : List Tm) :
    ∃ z, Active x d z := by
  obtain ⟨_,l,p⟩ := activeCover c d
  obtain ⟨t,e,a,i⟩ := h l
  obtain ⟨z,_,r,_⟩ := p t i e a
  exact ⟨z,r⟩

theorem Active.from (a : Active x d z) :
    ∃ t, Member x t ∧ t ∉ d ∧ Avoid d t z := by
  obtain ⟨t,p,i,r⟩ := a d
  exact ⟨t,p,i,r.toOrigin⟩

theorem Active.hit (a : Active x d z) (p : Most x (Avoid d u)) : Avoid d u z := by
  obtain ⟨l,h⟩ := p
  obtain ⟨t,b,i,r⟩ := a l
  exact (h t i b.1 b.2).trans r.toOrigin

theorem relax (p : Avoid (d++l) x y) : Avoid d x y :=
  p.map fun _ _ e => ⟨e.1,fun i => e.2 (List.mem_append.mpr (.inl i))⟩

theorem Active.refine (a : Active x d z) (c : Caught x) (l : List Tm) :
    ∃ u, Active x (d++l) u ∧ Avoid d u z := by
  obtain ⟨_,k,q⟩ := activeCover c (d++l)
  obtain ⟨t,m,i,p⟩ := a k
  obtain ⟨u,_,b,r⟩ := q t i m.1 m.2
  exact ⟨u,b,(relax r.toTarget).trans p.toOrigin⟩

end FrontierResearch.Origins
