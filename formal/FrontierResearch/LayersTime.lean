import FrontierResearch.LayersTimeSub

/-! Serialize each selected development inside out. The update of the
two counts is independent of the order in which the colours are used. -/
namespace FrontierResearch.Layers.Time
open Cofinal

variable {k : Counts} {c : Bool} {d q : Mark} {t f a b : Timed} {n m : Nat}

def Idle (c : Bool) (t : Timed) := t.redex (fun q => ¬ 0 < q.budget c)

theorem choice (c : Bool) (t : Timed) :
    Idle c t ∨ ∃ q b, t = .lam q b ∧ 0 < q.budget c := by
  cases t with
  | lam q b =>
    by_cases h : 0 < q.budget c
    · exact .inr ⟨q,b,rfl,h⟩
    · exact .inl h
  | _ => exact .inl True.intro

theorem idleApp (h : Idle c f) :
    round c (.app d f a) = .app d (round c f) (round c a) := by
  cases f with
  | lam q b =>
    change ¬ 0 < q.budget c at h
    simp [round,LT.dev,select,h]
  | _ => rfl

theorem activeApp (h : 0 < q.budget c) :
    round c (.app d (.lam q b) a) =
      LT.contract Mark.mix Mark.next d q (round c b) (round c a) := by
  simp [round,LT.dev,select,h]

theorem liftPath (F : Timed → Timed) (step : ∀ {x y}, Fire n m x y → Fire n m (F x) (F y))
    (p : Path (Fire n m) t b) : Path (Fire n m) (F t) (F b) := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (step h) ih

/-- The last clause covers a function position left uncontracted this
round, including the case of an application exposing a new lambda. -/
theorem develop (room : k c < counts n m c) (g : Good k t) :
    Path (Fire n m) t (round c t) ∧ Good (tick k c) (round c t) ∧
      (t.redex (Ready k) → Idle c t → (round c t).redex (Ready (tick k c))) := by
  induction t with
  | var =>
    exact ⟨.nil _,goodVar (g.root.step c),fun _ _ => True.intro⟩
  | lam q b ih =>
    obtain ⟨p,u,_⟩ := ih g.body
    exact ⟨liftPath (.lam q) Fire.lam p,goodLam (g.root.step c) u,
      fun r off => Ready.stay r off⟩
  | app d f a ihf iha =>
    obtain ⟨pf,uf,rf⟩ := ihf g.fn
    obtain ⟨pa,ua,_⟩ := iha g.arg
    have p := (liftPath (fun x => .app d x a) Fire.left pf).trans
      (liftPath (.app d (round c f)) Fire.right pa)
    rcases choice c f with idle|⟨q,b,rfl,on⟩
    · rw [idleApp idle]
      exact ⟨p,goodApp (g.root.step c) (rf g.redexes.1 idle) uf ua,fun _ _ => True.intro⟩
    rw [activeApp on]
    have r : Ready k q := g.redexes.1
    have step : Fire n m (.app d (.lam q (round c b)) (round c a))
        (LT.contract Mark.mix Mark.next d q (round c b) (round c a)) :=
      .root (r.allowed on room)
    have w := contract (g.root.step c) (r.advance on)
      (Good.body (b := round c b) (q := q) uf) ua
    exact ⟨p.trans (.one step),w.1,fun _ _ => w.2⟩

theorem startLimit (h : q.time = 0) : Limit (counts 0 0) q :=
  fun _ _ => h.symm ▸ Nat.zero_le _

theorem startRedex (s : t.redex (fun q => q.l = 0 ∨ q.r = 0)) (f : fresh t) :
    t.redex (Ready (counts 0 0)) := by
  cases t with
  | lam q b =>
    have z : q.time = 0 := f.1
    change q.l = 0 ∨ q.r = 0 at s
    intro c pos
    cases c <;> simp [Mark.budget,counts,z] at pos ⊢ <;> omega
  | _ => exact True.intro

theorem start (s : split t) (f : fresh t) : Good (counts 0 0) t := by
  induction t with
  | var => exact goodVar (startLimit f)
  | lam _ _ ih => exact goodLam (startLimit f.1) (ih s f.2)
  | app _ _ _ ihf iha =>
    exact goodApp (startLimit f.1) (startRedex s.1 f.2.1)
      (ihf s.2.1 f.2.1) (iha s.2.2 f.2.2)

theorem Good.done (g : Good (counts n m) t) : Finished n m t := by
  intro u fire
  induction fire with
  | @root d q b a h =>
    have r : Ready (counts n m) q := g.redexes.1
    rcases h with ⟨on,lt⟩|⟨on,lt⟩
    · exact Nat.ne_of_lt lt (r true on.1).2
    · exact Nat.ne_of_lt lt (r false on.1).2
  | lam _ ih => exact ih g.body
  | left _ ih => exact ih g.fn
  | right _ ih => exact ih g.arg

theorem reach (s : split t) (f : fresh t) {i j : Nat} (hi : i ≤ n) (hj : j ≤ m) :
    Path (Fire n m) t (square t i j) ∧ Good (counts i j) (square t i j) := by
  induction j with
  | zero =>
    induction i with
    | zero => exact ⟨.nil _,start s f⟩
    | succ i ih =>
      obtain ⟨p,g⟩ := ih (by omega)
      obtain ⟨r,u,_⟩ := develop (show counts i 0 true < counts n m true from hi) g
      have e : tick (counts i 0) true = counts (i+1) 0 := by funext d; cases d <;> rfl
      rw [e] at u
      exact ⟨p.trans r,u⟩
  | succ j ih =>
    obtain ⟨p,g⟩ := ih (by omega)
    obtain ⟨r,u,_⟩ := develop (show counts i j false < counts n m false from hj) g
    have e : tick (counts i j) false = counts i (j+1) := by funext d; cases d <;> rfl
    rw [e] at u
    exact ⟨p.trans r,u⟩

end FrontierResearch.Layers.Time

namespace FrontierResearch.Layers

theorem timings : Timings := by
  intro t s f i j
  obtain ⟨p,g⟩ := Time.reach s f (Nat.le_refl i) (Nat.le_refl j)
  exact ⟨p,g.done⟩

end FrontierResearch.Layers
