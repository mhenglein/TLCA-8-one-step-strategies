import FrontierResearch.AnchorFinite
import FrontierResearch.EndControls

/-! A single locked point is admissible although its ordinary window
certificate is impossible. Admitting two comparable names would be unsound. -/
namespace FrontierResearch.Anchors
open Beta Strategy Cofinal Protect Tail Block DirectedReturn
open Ray (stage targets Repeats develops)

variable {p q : Table Tm} {x y z u v w t : Tm} {A : Tm → Prop}

def node (n : Nat) := Strict.tag (Block.point n)

theorem self (n : Nat) : G.Edge (node n) (node n) :=
  Ray.edge (.lam (.appLeft (.appRight Residual.selfStep.2)))

theorem fixed (n : Nat) : star (node n) = node n := by
  change Strict.tag (star (Block.point n)) = _
  rw [Block.fixed n]
  rfl

theorem downOne (n) : G.Edge (node (n+1)) (node n) :=
  Ray.edge (.lam (.appRight (Ends.Chain.downOne n)))

theorem inject {i j} (e : node i = node j) : i = j :=
  Block.distinct (Tm.app.inj (Tm.lam.inj e)).2

theorem same (n) : Same G (node 0) (node n) := by
  induction n with
  | zero => exact refl G _
  | succ n ih => exact tr G ih (sym G (down G (.one (downOne n))))

def loops (l : List Nat) : Table Tm := l.map fun n => (node n,node n)

theorem valid (l) : G.Valid (loops l) := by
  intro u v m
  obtain ⟨n,_,e⟩ := List.mem_map.mp m
  cases e
  refine ⟨self n,fun t k => ?_⟩
  obtain ⟨j,_,e⟩ := List.mem_map.mp k
  exact (Prod.mk.inj e).2.symm.trans (Prod.mk.inj e).1

theorem safe (l) : G.Safe (loops l) := by
  intro u v m
  obtain ⟨n,_,e⟩ := List.mem_map.mp m
  cases e
  exact ⟨_,.nil _,by change G.Red (star (node n)) (node n); rw [fixed]; exact .nil _⟩

theorem good (l : List Nat) : Good (fun t => t ∈ l.map node) (loops l) := by
  intro e m
  obtain ⟨n,i,rfl⟩ := List.mem_map.mp m
  exact .inr ⟨node n,⟨0,fixed n⟩,List.mem_map.mpr ⟨n,i,rfl⟩,_,.nil _,.nil _⟩

theorem locked {n} (m : Fixed p (node n) (node n)) (r : Route p (node n) t) :
    t = node n := by
  apply r.snocInd (motive := fun u => u = node n) rfl
  rintro _ _ _ rfl e
  exact (e.2 _ m).symm

theorem beyond (l : List Tm) : ∃ k, ∀ n, k ≤ n → node n ∉ l := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons u l ih =>
    obtain ⟨k,f⟩ := ih
    by_cases b : ∃ i, u = node i
    · obtain ⟨i,rfl⟩ := b
      refine ⟨k+i+1,fun n h e => ?_⟩
      have j := inject ((List.mem_cons.mp e).resolve_right (f n (by omega)))
      omega
    exact ⟨k,fun n h e => b ⟨n,((List.mem_cons.mp e).resolve_right (f _ h)).symm⟩⟩

theorem single : G.Valid (loops [0]) ∧ G.Safe (loops [0]) ∧
    Unique (fun t => t ∈ [node 0]) ∧ Good (fun t => t ∈ [node 0]) (loops [0]) ∧
    ¬ Ends.Ready (loops [0]) := by
  refine ⟨valid _,safe _,fun u v _ _ m j _ =>
    (List.mem_singleton.mp m).trans (List.mem_singleton.mp j).symm,good [0],?_⟩
  intro a
  obtain ⟨l,f⟩ := Ends.cofinite a
  obtain ⟨n,m⟩ := beyond l
  have r := f _ (m (n+1) (by omega)) _ (same (n+1)) ⟨0,fixed (n+1)⟩
  exact Nat.succ_ne_zero n (inject (locked (n := 0) List.mem_cons_self r))

theorem double : G.Valid (loops [0,1]) ∧ G.Safe (loops [0,1]) ∧
    Good (fun t => t ∈ [node 0,node 1]) (loops [0,1]) ∧
    ¬ Share (G.Allows (loops [0,1])) (node 0) (node 1) := by
  refine ⟨valid _,safe _,good [0,1],?_⟩
  rintro ⟨t,r,s⟩
  have i := locked (n := 0) List.mem_cons_self r
  have j := locked (n := 1) (List.mem_cons_of_mem _ List.mem_cons_self) s
  exact Nat.zero_ne_one (inject (i.symm.trans j))

end FrontierResearch.Anchors
