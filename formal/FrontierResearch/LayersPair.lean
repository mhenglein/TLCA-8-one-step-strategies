import FrontierResearch.LayersClip

/-! Two readings of one term. Normalize their minimum first. The two
remaining readings can act only on disjoint sets of redexes. -/
namespace FrontierResearch.Layers
open Beta FrontierResearch.Layers.LT
variable {n : Nat} {t u : Credit} {w : Timed}

def takeBudget (c : Bool) : Timed → Credit := fn (Mark.budget c)
def least (q : Mark) := min q.l q.r
def shared : Timed → Credit := fn least

theorem read_erase (c : Bool) (w : Timed) : (takeBudget c w).erase = w.erase :=
  erase_fn _ _

theorem pair (e : t.erase = u.erase) :
    ∃ w : Timed, takeBudget true w = t ∧ takeBudget false w = u := by
  induction t generalizing u with
  | var p i =>
    cases u <;> simp only [erase,reduceCtorEq,Tm.var.injEq] at e
    rename_i q j
    subst j
    exact ⟨.var ⟨p,q,0⟩ i,rfl,rfl⟩
  | lam p _ ih =>
    cases u <;> simp only [erase,reduceCtorEq,Tm.lam.injEq] at e
    rename_i q b
    obtain ⟨w,rfl,rfl⟩ := ih e
    exact ⟨.lam ⟨p,q,0⟩ w,rfl,rfl⟩
  | app p _ _ ih jh =>
    cases u <;> simp only [erase,reduceCtorEq,Tm.app.injEq] at e
    rename_i q f a
    obtain ⟨v,rfl,rfl⟩ := ih e.1
    obtain ⟨z,rfl,rfl⟩ := jh e.2
    exact ⟨.app ⟨p,q,0⟩ v z,rfl,rfl⟩

theorem hom_budget (c : Bool) : Hom Mark.mix min (Mark.budget c) := by
  intro d q; cases c <;> rfl

theorem next_budget (c : Bool) (q : Mark) :
    q.next.budget c = Nat.pred (q.budget c) := by
  cases c <;> rfl

theorem hom_least : Hom Mark.mix min least := by
  intro d q
  simp only [least,Mark.mix]
  omega

theorem next_least (q : Mark) : least q.next = Nat.pred (least q) := by
  simp only [least,Mark.next,Nat.pred_eq_sub_one]
  omega

theorem split_iff (w : Timed) : split w ↔ depth 0 (shared w) := by
  rw [split,depth,shared,every_fn]
  have h : (fun q : Mark => q.l = 0 ∨ q.r = 0) = (fun q => least q ≤ 0) := by
    funext q
    unfold least
    apply propext
    omega
  rw [h]

theorem shared_depth (h : depth n (takeBudget true w)) : depth n (shared w) := by
  unfold takeBudget depth at h
  rw [depth,shared,every_fn]
  rw [every_fn] at h
  induction w with
  | var => trivial
  | lam _ _ ih => exact ih h
  | app _ f _ ih jh =>
    refine ⟨?_,ih h.2.1,jh h.2.2⟩
    cases f with
    | lam q => exact Nat.le_trans (Nat.min_le_left _ _) h.1
    | _ => trivial

def together : Timed → Timed := dev Mark.mix Mark.next (fun q => positive (least q))

theorem shared_together (w : Timed) : shared (together w) = greedy (shared w) :=
  fn_dev hom_least (fun _ => rfl) (fun q _ => next_least q) w

theorem together_perm (c : Bool) (w : Timed) :
    Perm (takeBudget c w) (takeBudget c (together w)) := by
  induction w with
  | var => exact .var _ _
  | lam _ _ ih => exact .lam ih
  | app d f a ih jh =>
    cases f with
    | var | app => exact .app ih jh
    | lam q b =>
      cases ih with
      | lam i =>
        unfold takeBudget together
        rw [dev_beta]
        split
        · next e =>
          rw [fn_contract (hom_budget c) (next_budget c q)]
          have p := of_decide_eq_true e
          have z : 0 < q.budget c := by
            change 0 < min q.l q.r at p
            cases c <;> simp [Mark.budget] <;> omega
          exact .beta z i jh
        · exact .app (.lam i) jh

theorem together_path (c : Bool) (w : Timed) (n : Nat) :
    Perms (takeBudget c w) (takeBudget c (rep together w n)) := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact ih.trans (.one (together_perm c _))

theorem separate (h : depth n (takeBudget true w)) : split (rep together w n) := by
  rw [split_iff,rep_map together greedy shared shared_together]
  exact normal_depth (greedy_normal (shared_depth h))

theorem take_round (c : Bool) (w : Timed) :
    takeBudget c (round c w) = greedy (takeBudget c w) :=
  fn_dev (test := select c) (check := positive) (hom_budget c) (fun _ => rfl) (fun q _ => next_budget c q) w

theorem take_rounds (c : Bool) (w : Timed) (n : Nat) :
    takeBudget c (rep (round c) w n) = rep greedy (takeBudget c w) n :=
  rep_map _ _ _ (take_round c) _ _

end FrontierResearch.Layers
