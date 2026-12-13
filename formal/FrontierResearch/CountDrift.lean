import FrontierResearch.CountTransport
import FrontierResearch.CountRange

/-! In the absence of an infinite internal family, every reduct must
have an unbounded weak head path. A failure of escape then bars all
periodic starts from the tail, even by changing the preceding steps. -/
namespace FrontierResearch.Count
open Beta Tm Cofinal Strategy
variable {x y z u v w a b t : Tm}
open Protect Block Ends
open Tail (G)
open Ray (stage develops targets)
variable {l : List Tm}

def Unbounded (x : Tm) := ∀ l : List Tm, ∃ y, Path Head x y ∧ y ∉ l

theorem trail (r : Path Head x y) :
    ∃ l : List Tm, x ∈ l ∧ ∀ u ∈ l, ∀ v, Head u v → v ∈ l ∨ u = y := by
  induction r with
  | nil => exact ⟨[_],.head _,fun _ m _ _ => .inr (List.mem_singleton.mp m)⟩
  | @cons a b _ e _ ih =>
    obtain ⟨l,h,g⟩ := ih
    refine ⟨a::l,.head _,fun u m v p => ?_⟩
    rcases List.mem_cons.mp m with rfl|k
    · exact .inl (.tail _ (e.unique p ▸ h))
    exact (g _ k _ p).imp_left (.tail _)

theorem forward (h : Unbounded x) (r : Path Head x y) : Unbounded y := by
  obtain ⟨k,a,f⟩ := trail r
  intro l
  obtain ⟨z,p,g⟩ := h (k ++ l)
  have both : z ∈ k ∨ Path Head y z := by
    apply p.snocInd (motive := fun t => t ∈ k ∨ Path Head y t) (.inl a)
    rintro u v _ (m|m) e
    · exact (f u m v e).imp_right fun (d : u = y) => .one (d ▸ e)
    exact .inr (m.trans (.one e))
  exact ⟨z,both.resolve_left (fun i => g (List.mem_append.mpr (.inl i))),
    fun i => g (List.mem_append.mpr (.inr i))⟩

theorem leave (h : Unbounded x) (a : Tm) : ∃ y, Path Head x y ∧ ¬ Path Head y a := by
  by_cases r : Path Head x a
  · have g := forward h r
    obtain ⟨b,p,k⟩ := g [a]
    cases p with
    | nil => exact (k (.head _)).elim
    | @cons _ c _ e _ =>
      refine ⟨c,r.trans (.one e),fun t => ?_⟩
      obtain ⟨l,i,f⟩ := trail t
      obtain ⟨z,d,m⟩ := forward g (.one e) l
      apply m
      apply d.snocInd (motive := fun u => u ∈ l) i
      intro u v _ a' s
      rcases f _ a' _ s with q|rfl
      · exact q
      exact (e.unique s) ▸ i
  exact ⟨x,.nil _,r⟩

theorem drift (h : Unbounded x) : Drifts x := by
  intro l
  induction l generalizing x with
  | nil => exact ⟨x,.nil _,by simp [Miss]⟩
  | cons a l ih =>
    obtain ⟨y,r,b⟩ := leave h a
    obtain ⟨z,t,d⟩ := ih (forward h r)
    refine ⟨z,r.trans t,fun u m p => ?_⟩
    rcases List.mem_cons.mp m with rfl|k
    · exact b (t.trans p)
    exact d u k p

def Narrow (x : Tm) := ∀ u, G.Red x u → ¬ Wide u

theorem unbounded (a : Infinite x) (h : Narrow x) : Unbounded x := by
  intro l
  obtain ⟨m,f⟩ := far h l
  obtain ⟨t,i,p,k⟩ := a m
  obtain ⟨z,j,b⟩ := standard (reaches G p.recurs i)
  exact ⟨z,j,fun r => f t k p z r (headRed j) b⟩

theorem driftAfter (a : Infinite x) (h : Narrow x) (r : G.Red x y) : Drifts y :=
  drift (unbounded (Root.more a (down G r)) (fun _ j => h _ (r.trans j)))

end FrontierResearch.Count
