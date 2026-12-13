import FrontierResearch.PeakCut

/-! Enumerate parallel developments by syntax. The root can
contract only if the original function was already a lambda. -/
namespace FrontierResearch.Peak
open Beta Tm Strategy Cofinal Protect Tail Block Phase
open Ray (stage develops)
open Diagonal (size)
variable {t u v x y z : Tm} {k n : Nat}

def outcomes : Tm → List Tm
  | var i => [var i]
  | lam b => (outcomes b).map lam
  | app f a =>
    let keep := (outcomes f).flatMap fun g => (outcomes a).map (app g)
    match f with
    | lam b => keep ++ (outcomes b).flatMap fun c => (outcomes a).map (beta c)
    | _ => keep

theorem covers (p : Par x y) : y ∈ outcomes x := by
  induction p with
  | var => exact .head _
  | lam _ ih => exact List.mem_map.mpr ⟨_,ih,rfl⟩
  | @app f g a b _ _ ih jh =>
    have m : app g b ∈ ((outcomes f).flatMap fun w => (outcomes a).map (app w)) :=
      List.mem_flatMap.mpr ⟨g,ih,List.mem_map.mpr ⟨b,jh,rfl⟩⟩
    cases f with
    | lam => exact List.mem_append.mpr (.inl m)
    | _ => exact m
  | @beta b c a d _ _ ih jh =>
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨c,ih,List.mem_map.mpr ⟨d,jh,rfl⟩⟩))

theorem exactList (m : y ∈ outcomes x) : Par x y := by
  induction x using outcomes.induct generalizing y with
  | case1 => rw [List.mem_singleton.mp m]; exact .var _
  | case2 _ ih =>
    obtain ⟨_,a,rfl⟩ := List.mem_map.mp m
    exact .lam (ih a)
  | case3 a b ha hf hb =>
    rw [outcomes] at m
    rcases List.mem_append.mp m with k|k
    · obtain ⟨_,r,h⟩ := List.mem_flatMap.mp k
      obtain ⟨_,t,rfl⟩ := List.mem_map.mp h
      exact .app (hf r) (ha t)
    obtain ⟨_,r,h⟩ := List.mem_flatMap.mp k
    obtain ⟨_,t,rfl⟩ := List.mem_map.mp h
    exact .beta (hb r) (ha t)
  | case4 f a ne ha hf =>
    have h : y ∈ ((outcomes f).flatMap fun g => (outcomes a).map (app g)) := by
      cases f with
      | lam b => exact (ne b rfl).elim
      | _ => exact m
    obtain ⟨_,r,t⟩ := List.mem_flatMap.mp h
    obtain ⟨_,s,rfl⟩ := List.mem_map.mp t
    exact .app (hf r) (ha s)

end FrontierResearch.Peak
