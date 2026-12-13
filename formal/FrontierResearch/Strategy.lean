import FrontierResearch.Triangle
import FrontierResearch.Cofinal

/-! Specialization to full beta reduction on de Bruijn terms. -/
namespace FrontierResearch.Strategy
open Beta Cofinal

theorem trans {u v w : Tm} (a : Multi u v) (b : Multi v w) : Multi u w := by
  induction b with
  | refl => exact a
  | tail _ e ih => exact .tail ih e

theorem project {u v w : Tm} (h : Par u v) (p : Multi u w) : Multi v (star w) := by
  induction p with
  | refl => exact par_imp_multi (par_star h)
  | tail _ e ih =>
    exact trans ih (par_imp_multi (par_star (par_star (step_imp_par e))))

abbrev StepList (x y : Tm) := y ∈ steps x

theorem toPath {u v : Tm} (h : Multi u v) : Path StepList u v := by
  induction h with
  | refl => exact .nil _
  | tail _ e ih => exact ih.trans (.one ((mem_steps_iff_step _ _).mpr e))

theorem ofPath {u v : Tm} (h : Path StepList u v) : Multi u v := by
  induction h with
  | nil => exact .refl _
  | cons e _ ih => exact trans (.tail (.refl _) ((mem_steps_iff_step _ _).mp e)) ih

def betaSystem : System Tm where
  next := steps
  dev := star
  develops x := toPath (par_imp_multi (par_star (par_refl x)))
  project x y w h r := by
    apply toPath
    apply project _ (ofPath r)
    rcases h with e | rfl
    · exact step_imp_par ((mem_steps_iff_step _ _).mp e)
    · exact par_star (par_refl _)

/-- A finite cover by depth and largest de Bruijn index. -/
def terms : Nat → List Tm
  | 0 => []
  | n+1 =>
    let ts := terms n
    (List.range (n+1)).map Tm.var ++ ts.map Tm.lam ++
      ts.flatMap fun x => ts.map (Tm.app x)

def syntaxCover : Cover Tm where
  atDepth := terms
  full := by
    intro t
    induction t with
    | var i =>
      refine ⟨i+1,fun n h => ?_⟩
      cases n with
      | zero => omega
      | succ n =>
        exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
          (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩))))
    | lam b ih =>
      obtain ⟨k,hk⟩ := ih
      refine ⟨k+1,fun n h => ?_⟩
      cases n with
      | zero => omega
      | succ n =>
        exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
          (List.mem_map.mpr ⟨b,hk n (by omega),rfl⟩))))
    | app x y ihx ihy =>
      obtain ⟨k,hk⟩ := ihx
      obtain ⟨l,hl⟩ := ihy
      refine ⟨max k l + 1,fun n h => ?_⟩
      cases n with
      | zero => omega
      | succ n =>
        exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
          ⟨x,hk n (by omega),List.mem_map.mpr ⟨y,hl n (by omega),rfl⟩⟩))

/-- No fuel, history or convertibility promise. -/
def A (x : Tm) : Tm := betaSystem.chooseStep syntaxCover x

theorem oneStep (x : Tm) :
    ((∀ y, ¬ Step x y) ∧ A x = x) ∨ Step x (A x) := by
  rcases betaSystem.legal syntaxCover x with ⟨e,h⟩ | e
  · change steps x = [] at e
    refine .inl ⟨fun y hy => ?_,h⟩
    have m := (mem_steps_iff_step x y).mpr hy
    simp [e] at m
  · exact .inr ((mem_steps_iff_step _ _).mp e)

theorem cofinal {x y : Tm} (h : Multi x y) :
    ∃ n, Multi y (System.iterate A x n) := by
  obtain ⟨n,e⟩ := betaSystem.cofinal syntaxCover (x := x) (y := y) (toPath h)
  exact ⟨n,ofPath e⟩

end FrontierResearch.Strategy
