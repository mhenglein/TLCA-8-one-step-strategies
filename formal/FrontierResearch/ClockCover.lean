import FrontierResearch.ClockDispatch

/-! The construction covers the entire conversion class of every
tag, including ancestors that have no visible counter at first. -/
namespace FrontierResearch.Clock
open Beta Strategy Enumeration Strict Cofinal
open RedirectCore (iterate_add)

def Tagged (x : Tm) := ∃ t, Converts x (tag G t)
variable (p : Engine) {a b x y t : Tm}

theorem payload (m : Converts (tag a x) (tag b y)) : Converts x y := by
  obtain ⟨w,u,v⟩ := joined m
  obtain ⟨c,s,rfl,_,r⟩ := splitPath u
  obtain ⟨d,t,e,_,k⟩ := splitPath v
  have eq : s = t := congrArg value e
  subst t
  exact (converted r).trans (graph.reverse (converted k))

theorem packMeeting {s t : State} (e : Converts (pack s) (pack t)) :
    Intersect (run p) (pack s) (pack t) := by
  obtain ⟨i,j,h⟩ := p.meet s t (payload e)
  exact ⟨i,j,by rw [point,point,h]⟩

def Entered (x : Tm) := ∃ i, active (System.iterate (run p) x i)

theorem agrees (n : ¬ Entered p x) (i) :
    System.iterate (run p) x i = System.iterate p.fallback.f x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [System.iterate,run,if_neg (show ¬ active (System.iterate (run p) x i)
      from fun e => n ⟨i,e⟩),ih,System.iterate]

theorem activates (r : Multi (tag G t) x) : active x := by
  obtain ⟨c,y,rfl,s,_⟩ := splitPath r
  exact activeTag (acceptsAll s)

theorem entry : Entered p x ↔ Tagged x := by
  constructor
  · rintro ⟨i,h⟩
    have m := Bool.and_eq_true_iff.mp h
    have e := of_decide_eq_true m.1
    have r := orbitRed (legal p) x i
    rw [e] at r
    exact ⟨_,converted (Strategy.trans r (both (returned m.2) (.refl _)))⟩
  rintro ⟨t,h⟩
  obtain ⟨z,xz,tz⟩ := joined h
  obtain ⟨i,r⟩ := p.fallback.catchUp _ _ xz
  apply Classical.byContradiction
  intro n
  exact n ⟨i,by rw [agrees p n]; exact activates (Strategy.trans tz r)⟩

theorem reaches (e : Tagged x) : ∃ i s, System.iterate (run p) x i = pack s := by
  obtain ⟨n,m⟩ := (entry p).mpr e
  have k := Bool.and_eq_true_iff.mp m
  have eq := of_decide_eq_true k.1
  obtain ⟨i,j,r⟩ := restore p k.2 (value (System.iterate (run p) x n))
  exact ⟨n+i,_,(iterate_add (run p) x n i).trans
    ((congrArg (fun u => System.iterate (run p) u i) eq).trans r)⟩

theorem covers (h : Tagged x) (c : Converts x y) : Intersect (run p) x y := by
  have hy : Tagged y := by
    obtain ⟨t,e⟩ := h
    exact ⟨t,(graph.reverse c).trans e⟩
  obtain ⟨i,s,e⟩ := reaches p h
  obtain ⟨j,t,d⟩ := reaches p hy
  have m := (graph.reverse (converted (orbitRed (legal p) x i))).trans
    (c.trans (converted (orbitRed (legal p) y j)))
  rw [e,d] at m
  obtain ⟨a,b,u⟩ := packMeeting p m
  exact ⟨i+a,j+b,by rw [iterate_add,iterate_add,e,d,u]⟩

theorem catches : Catches (run p) := by
  intro x y r
  by_cases h : Tagged x
  · obtain ⟨i,j,e⟩ := covers p h (converted r)
    exact ⟨i,by rw [e]; exact orbitRed (legal p) _ _⟩
  obtain ⟨i,k⟩ := p.fallback.catchUp _ _ r
  exact ⟨i,by rw [agrees p (fun a => h ((entry p).mp a))]; exact k⟩

end FrontierResearch.Clock
