import FrontierResearch.EndProduct

/-! It suffices to test deletion in classes with a periodic root redex.
An arbitrary term carrying an infinite periodic class need not itself
be periodic. -/
namespace FrontierResearch.Ends.Root
open Beta Tm Strategy Cofinal Protect Block
open Tail (G)
open Ray (stage develops)
variable {x y f g a b t u v : Tm} {l m : List Tm} {i j : Nat}

def RootCase := ∀ b a, Periodic (app (lam b) a) → Infinite (app (lam b) a) →
  EscapeAt (app (lam b) a)

def NoRoot (x : Tm) := ∀ i b a, stage x i ≠ app (lam b) a

theorem noRoot (a0 : NoRoot (app f a)) (p : Periodic (app f a)) :
    Stable f ∧ Periodic f ∧ Periodic a := by
  have b (n : Nat) : stage (app f a) n = app (stage f n) (stage a n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change star (stage (app f a) n) = app (star (stage f n)) (star (stage a n))
      rw [ih]
      cases k : stage f n with
      | lam t => exact (a0 _ _ _ (ih.trans (by rw [k]))).elim
      | var | app => rfl
  obtain ⟨n,h⟩ := p
  unfold Period at h
  rw [b] at h
  have d := Tm.app.inj h
  have pf : Periodic f := ⟨n,d.1⟩
  refine ⟨?_,pf,n,d.2⟩
  intro u m
  obtain ⟨w,e,_⟩ := Diagonal.unLam (ofPath (pf.recurs _ m))
  exact a0 0 w a (congrArg (app · a) e)

theorem more (h : Infinite x) (e : Same G x t) : Infinite t := by
  intro l
  obtain ⟨v,i,d,n⟩ := h l
  exact ⟨v,tr G (sym G e) i,d,n⟩

theorem earlier (s : EscapeAt t) (e : Same G x t) : EscapeAt x := by
  intro l
  obtain ⟨v,i,d,r,f,j⟩ := s l
  exact ⟨v,tr G e i,d,r,f,fun u n a b => j u n (tr G (sym G e) a) b⟩

def strip : Tm → Tm
  | lam a => a
  | t => t

theorem underBinder (h : EscapeAt x) : EscapeAt (lam x) := by
  intro l
  obtain ⟨y,e,d,r,m,j⟩ := h (l.map strip)
  have b := wrap (show Member x y from ⟨e,d⟩)
  have safe (u : Tm) (k : u ∉ l.map strip) : lam u ∉ l :=
    fun i => k (List.mem_map.mpr ⟨_,i,rfl⟩)
  refine ⟨_,b.1,b.2,safe _ r,m.map lam,fun t n i d => ?_⟩
  obtain ⟨u,rfl,a⟩ := unwrap ⟨i,d⟩
  exact lift lam Step.lam safe (j u (fun m => n (List.mem_map.mpr ⟨u,m,rfl⟩)) a.1 a.2)

theorem inductionStep (c : RootCase) (x : Tm) (p : Periodic x) (h : Infinite x) :
    EscapeAt x := by
  induction x with
  | var i =>
    obtain ⟨t,e,d,m⟩ := h [var i]
    have r := reaches G d.recurs e
    cases r with
    | nil => exact (m (.head _)).elim
    | cons u _ => cases Ray.single u
  | lam x ih =>
    apply underBinder
    obtain ⟨y,e,b⟩ := unwrap (show Member (lam x) (lam x) from ⟨refl G _,p⟩)
    cases Tm.lam.inj e
    apply ih b.2
    intro l
    obtain ⟨t,i,d,m⟩ := h (l.map lam)
    obtain ⟨u,rfl,a⟩ := unwrap ⟨i,d⟩
    exact ⟨u,a.1,a.2,fun j => m (List.mem_map.mpr ⟨u,j,rfl⟩)⟩
  | app f a ih jh =>
    by_cases k : ∃ n b u, stage (app f a) n = app (lam b) u
    · obtain ⟨n,b,u,r⟩ := k
      have e := down G (develops (app f a) n)
      obtain ⟨i,v⟩ := p
      have q : Periodic (stage (app f a) n) := ⟨i,Phase.shift v n⟩
      rw [r] at q e
      exact earlier (c b u q (more h e)) e
    obtain ⟨s,pf,pa⟩ := noRoot (fun i b u m => k ⟨i,b,u,m⟩) p
    by_cases i : Infinite f
    · by_cases j : Infinite a
      · exact cross s i j
      obtain ⟨m,d⟩ := small j
      exact oneLeft s pa (ih pf i) d
    obtain ⟨l,d⟩ := small i
    by_cases j : Infinite a
    · exact oneRight s pf (jh pa j) d
    obtain ⟨m,b⟩ := small j
    apply False.elim
    apply large (l := Box l m) h
    intro t y
    obtain ⟨x,z,rfl,k,w⟩ := unpair s y
    exact box (d _ k) (b _ w)

theorem criterion : EscapeCondition ↔ RootCase := by
  refine ⟨fun c _ _ _ i => c _ i,fun c x h => ?_⟩
  obtain ⟨t,e,d,_⟩ := h []
  exact earlier (inductionStep c t d (more h e)) e

theorem sufficient (c : RootCase) : ProtectBeta.Goal := Ends.sufficient (criterion.mpr c)

end FrontierResearch.Ends.Root
