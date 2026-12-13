import FrontierResearch.ProtectExtend

/-! A computable sound test need only cover pairs of recurrent forks.
Outside its coverage, an exception requires actual reduction witnesses. -/
namespace FrontierResearch.Protect
open Cofinal DirectedReturn StrictSchedule
variable {α : Type} {g : System α} {p q : Table α} {x y z : α}

structure Test (g : System α) where
  close : α → α → Bool
  sound : ∀ x y, close x y → Same g x y
  self : ∀ x, close x x

variable (b : Test g)
def Critical (g : System α) (u : α) := g.Red (g.dev u) u ∧ Fork g u
def Gap (x : α) := ∃ u v, g.Red x u ∧ g.Red x v ∧ Critical g u ∧ Critical g v ∧
  b.close u v = false

theorem gapTransfer (s : Same g x y) (h : Gap b x) : Gap b y := by
  obtain ⟨u,v,xu,xv,r,t,d⟩ := h
  exact ⟨u,v,reaches g ((recurrent_iff g).mpr r.1) (tr g (sym g s) (down g xu)),
    reaches g ((recurrent_iff g).mpr t.1) (tr g (sym g s) (down g xv)),r,t,d⟩

def Guard (p : Table α) :=
  ∀ e ∈ p, ∀ f ∈ p, b.close e.1 f.1 = false ∨
    Share (Fixed p) e.1 f.1 ∨ Gap b e.1

theorem ready (h : Guard b p) (a : ¬ Gap b x) : Ready g p x := by
  rintro u v xu xv ⟨r,k,j,m⟩ ⟨t,l,i,n⟩
  rcases h (u,j) m (v,i) n with bad|yes|gap
  · exact (a ⟨u,v,reaches g r xu,reaches g t xv,
      ⟨(recurrent_iff g).mp r,k⟩,⟨(recurrent_iff g).mp t,l⟩,bad⟩).elim
  · exact yes
  exact (a (gapTransfer b (sym g xu) gap)).elim

theorem protect (h : Guard b p) (sub : p ⊆ q) (near : Local g p q x)
    (endpt : Gap b x ∨ ∃ z, Collected g q x z) : Guard b q := by
  intro e m f n
  by_cases test : b.close e.1 f.1 = true
  · right
    have r := b.sound _ _ test
    by_cases a : Same g x e.1
    · rcases endpt with bad|⟨z,u⟩
      · exact .inr (gapTransfer b a bad)
      exact .inl ⟨z,u _ _ m a,u _ _ n (tr g a r)⟩
    have i : e ∈ p := Classical.byContradiction fun no => a (near _ ⟨_,m,no⟩)
    have j : f ∈ p := Classical.byContradiction fun no =>
      a (tr g (near _ ⟨_,n,no⟩) (sym g r))
    rcases h e i f j with c|⟨w,r,s⟩|gap
    · simp [test] at c
    · exact .inl ⟨w,r.map fun _ _ m => sub m,s.map fun _ _ m => sub m⟩
    exact .inr gap
  exact .inl (by simp [test])

variable [DecidableEq α] (a : Cover α)

def forkTest (g : System α) (u : α) : Probe (Fork g u) :=
  (Probe.check (∃ v ∈ g.next u, ∃ w ∈ g.next u, v ≠ w)).iff
    ⟨fun ⟨v,m,w,n,h⟩ => ⟨v,w,m,n,h⟩,fun ⟨v,w,m,n,h⟩ => ⟨v,m,w,n,h⟩⟩

def critTest (g : System α) (u : α) : Probe (Critical g u) :=
  (paths a g.Edge (g.dev u) u).both (forkTest g u)

def gapTest (x : α) : Probe (Gap b x) :=
  Probe.someOf (p := fun u => ∃ v, g.Red x u ∧ g.Red x v ∧
      Critical g u ∧ Critical g v ∧ b.close u v = false) a fun u =>
    Probe.someOf (p := fun v => g.Red x u ∧ g.Red x v ∧
      Critical g u ∧ Critical g v ∧ b.close u v = false) a fun v =>
      (paths a g.Edge x u).both ((paths a g.Edge x v).both
        ((critTest a g u).both ((critTest a g v).both (Probe.check (b.close u v = false)))))

def guardTest (p : Table α) : Probe (Guard b p) :=
  Probe.every (p := fun (e : α × α) => ∀ f ∈ p, b.close e.1 f.1 = false ∨
      Share (Fixed p) e.1 f.1 ∨ Gap b e.1) p fun e =>
    Probe.every (p := fun (f : α × α) => b.close e.1 f.1 = false ∨
      Share (Fixed p) e.1 f.1 ∨ Gap b e.1) p fun f =>
      either (Probe.check (b.close e.1 f.1 = false)) (either
        (Probe.someOf (p := fun z => Path (Fixed p) e.1 z ∧ Path (Fixed p) f.1 z) a fun z =>
          (paths a (Fixed p) e.1 z).both (paths a (Fixed p) f.1 z)) (gapTest b a e.1))

def rule : Rule g where
  good := Guard b
  skip := Gap b
  check := guardTest b a
  except := gapTest b a
  start := by simp [Guard]
  extend := by
    intro p x y hp hs h m
    by_cases k : Gap b x
    · obtain ⟨q,u,n⟩ := localExtension g hp hs x
      exact ⟨q,u,protect b h u.1 n (.inl k),.inr k⟩
    obtain ⟨q,z,u,n,w,s,t⟩ := collect g hp hs (ready b h k) m
    exact ⟨q,u,protect b h u.1 n (.inr ⟨z,w⟩),.inl ⟨z,s,t⟩⟩

end FrontierResearch.Protect
