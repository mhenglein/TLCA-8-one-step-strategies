import FrontierResearch.TailProgram

/-! Serialize a parallel step so that at every intermediate term the
remaining work is still a single parallel step. All possible parallel
endpoints lie in a computable finite ball. -/
namespace FrontierResearch.Ray
open Beta Tm Strategy Cofinal Protect Tail Diagonal

variable {x y u v z : Tm}

theorem edge (e : Step x y) : G.Edge x y := (mem_steps_iff_step _ _).mpr e
theorem single (e : G.Edge x y) : Step x y := (mem_steps_iff_step _ _).mp e

abbrev Segment (z : Tm) := Path (fun a b => G.Edge a b ∧ Par a z)

theorem lift (f : Tm → Tm) (s : ∀ a b, Step a b → Step (f a) (f b))
    (h : ∀ a, Par a z → Par (f a) v) (m : Segment z x y) : Segment v (f x) (f y) := by
  induction m with
  | nil => exact .nil _
  | cons e _ ih => exact .cons ⟨edge (s _ _ (single e.1)),h _ e.2⟩ ih

theorem serialize (a : Par x y) : Segment y x y := by
  induction a with
  | var => exact .nil _
  | lam _ ih => exact lift lam (fun _ _ => Step.lam) (fun _ => Par.lam) ih
  | @app f g u v p q ih jh =>
    exact (lift (app · u) (fun _ _ => Step.appLeft) (fun _ e => Par.app e q) ih).trans
      (lift (app g) (fun _ _ => Step.appRight) (fun _ => Par.app (par_refl g)) jh)
  | @beta b c u v p q ih jh =>
    exact (lift (fun t => app (lam t) u) (fun _ _ e => .appLeft (.lam e))
      (fun _ e => Par.beta e q) ih).trans
      ((lift (app (lam c)) (fun _ _ => Step.appRight)
        (fun _ => Par.beta (par_refl c)) jh).trans
        (.one ⟨edge (.root _ _),.beta (par_refl _) (par_refl _)⟩))

theorem append {i j} (m : y ∈ ball G x i) (n : z ∈ ball G y j) :
    z ∈ ball G x (i+j) := by
  induction j generalizing z with
  | zero => exact (List.mem_singleton.mp n).symm ▸ m
  | succ j ih =>
    rcases List.mem_append.mp n with k|k
    · exact grow G (Nat.le_succ _) (ih k)
    obtain ⟨w,r,s⟩ := List.mem_flatMap.mp k
    exact endStep G (ih r) s

theorem inside {i} (f : Tm → Tm) (s : ∀ a b, Step a b → Step (f a) (f b))
    (m : y ∈ ball G x i) : f y ∈ ball G (f x) i := by
  induction i generalizing y with
  | zero => exact List.mem_singleton.mpr (congrArg f (List.mem_singleton.mp m))
  | succ i ih =>
    rcases List.mem_append.mp m with k|k
    · exact grow G (Nat.le_succ _) (ih k)
    obtain ⟨w,r,t⟩ := List.mem_flatMap.mp k
    exact endStep G (ih r) (edge (s _ _ (single t)))

def targets (x : Tm) := ball G x (size x)

theorem finite (p : Par x y) : y ∈ targets x := by
  unfold targets
  induction p with
  | var => exact center G _ _
  | lam _ ih => exact grow G (Nat.le_succ _) (inside lam (fun _ _ => Step.lam) ih)
  | @app f g a b _ _ ih jh =>
    exact grow G (Nat.le_succ _) (append (inside (app · a) (fun _ _ => Step.appLeft) ih)
      (inside (app g) (fun _ _ => Step.appRight) jh))
  | @beta b c a d _ _ ih jh =>
    have k := append (inside (fun t => app (lam t) a) (fun _ _ e => .appLeft (.lam e)) ih)
      (inside (app (lam c)) (fun _ _ => Step.appRight) jh)
    exact grow G (by simp [size]) (endStep G k (edge (.root _ _)))

end FrontierResearch.Ray
