import FrontierResearch.ProtectRule

/-! Programs for the two finite tests. -/
namespace FrontierResearch.Protect
open Cofinal Eff StrictSchedule
variable {α δ : Type} [DecidableEq α] [Numbered α]
  {g : System α} {a : Cover α} {b : Test g} {c n : δ → Nat} {x y : δ → α}

def Effective (b : Test g) :=
  ∀ {δ : Type} {c : δ → Nat} {x y : δ → α}, C c x → C c y →
    C c (fun i => b.close (x i) (y i))

omit [DecidableEq α] in
theorem negative (eff : Effective b) (hx : C c x) (hy : C c y) :
    C c (fun i => decide (b.close (x i) (y i) = false)) :=
  (eff hx hy).not.congr fun i => by simp

theorem reachCode (d : Development g) (cov : Covered a)
    (hx : C c x) (hy : C c y) (hn : C c n) :
    C c (fun i => (paths a g.Edge (x i) (y i)).test (n i)) :=
  C.path (r := fun _ => g.Edge) cov (by intro δ c k v w _; exact d.edge) hx hy hn

theorem critCode (d : Development g) (cov : Covered a) (hx : C c x) (hn : C c n) :
    C c (fun i => (critTest a g (x i)).test (n i)) := by
  have l := d.next.eval hx
  have f := l.any (g := fun i v => (g.next (x i)).any fun w => !decide (v = w))
    ((l.carry α).any (g := fun z w => !decide (z.2 = w))
      (((C.arg c α).carry α).eq (C.arg _ α)).not)
  have k : C c (fun i => decide (∃ v ∈ g.next (x i), ∃ w ∈ g.next (x i), v ≠ w)) :=
    f.truth fun i => by simp
  exact (reachCode d cov (d.dev.eval hx) hx hn).and k

theorem gapCode (eff : Effective b) (d : Development g) (cov : Covered a)
    (hx : C c x) (hn : C c n) :
    C c (fun i => (gapTest b a (x i)).test (n i)) := by
  have u := C.arg c α
  have v := C.arg (extra c α) α
  have t := (hn.carry α).carry α
  have r := (reachCode d cov (hx.carry α) u (hn.carry α)).carry α
  have s := reachCode d cov ((hx.carry α).carry α) v t
  have k := r.and (s.and ((critCode d cov (u.carry _) t).and
    ((critCode d cov v t).and (negative eff (u.carry _) v))))
  let pair (i : δ) (j l : α) :=
    (paths a g.Edge (x i) j).test (n i) && ((paths a g.Edge (x i) l).test (n i) &&
      ((critTest a g j).test (n i) && ((critTest a g l).test (n i) &&
      decide (b.close j l = false))))
  exact (cov hn).any (g := fun i j => (a.atDepth (n i)).any (pair i j))
    ((cov (hn.carry _)).any (g := fun z => pair z.1 z.2) k)

theorem guardCode (eff : Effective b) (d : Development g) (cov : Covered a)
    {p : δ → Table α} (hp : C c p) (hn : C c n) :
    C c (fun i => (guardTest b a (p i)).test (n i)) := by
  have u := (C.arg c (α × α)).fst.carry (α × α)
  have v := (C.arg (extra c (α × α)) (α × α)).fst
  have t := (hn.carry (α × α)).carry (α × α)
  have h := (hp.carry (α × α)).carry (α × α)
  have r := C.arg (extra (extra c (α × α)) (α × α)) α
  let meet (i : δ) (j l w : α) :=
    (paths a (Fixed (p i)) j w).test (n i) && (paths a (Fixed (p i)) l w).test (n i)
  have m := (cov t).any (g := fun z => meet z.1.1 z.1.2.1 z.2.1)
    ((C.route cov (h.carry _) (u.carry _) r (t.carry _)).and
      (C.route cov (h.carry _) (v.carry _) r (t.carry _)))
  let test (i : δ) (j l : α × α) :=
    decide (b.close j.1 l.1 = false) ||
      ((a.atDepth (n i)).any (meet i j.1 l.1) || (gapTest b a j.1).test (n i))
  exact hp.all (g := fun i j => (p i).all (test i j))
    ((hp.carry _).all (g := fun z => test z.1 z.2)
      ((negative eff u v).or (m.or (gapCode eff d cov u t))))

theorem strategy (eff : Effective b) (d : Development g) (cov : Covered a)
    (onto : ∀ n, ∃ x : α, code x = n) :
    ∃ f, Rewriting.Total f ∧ Outcome g (Gap b) f :=
  runRule (rule b a) ⟨guardCode eff d cov,gapCode eff d cov⟩ d cov onto

end FrontierResearch.Protect
