import FrontierResearch.EndParts

/-! One infinite coordinate can avoid all forbidden projections.
If both coordinates are infinite, move one at a time, choosing
their order separately for each target. -/
namespace FrontierResearch.Ends.Root
open Beta Tm Strategy Cofinal Protect Block
open Tail (G)
open Ray (stage develops)
variable {x y f g a b t u v : Tm} {l m : List Tm} {i j : Nat}

def Box (l m : List Tm) := l.flatMap fun a => m.map (app a)

theorem box (h : x ∈ l) (k : y ∈ m) : app x y ∈ Box l m :=
  List.mem_flatMap.mpr ⟨x,h,List.mem_map.mpr ⟨y,k,rfl⟩⟩

def All (x : Tm) (l : List Tm) := ∀ t, Member x t → t ∈ l

theorem small (h : ¬ Infinite x) : ∃ l, All x l := by
  apply Classical.byContradiction
  intro b
  apply h
  intro l
  apply Classical.byContradiction
  exact fun n => b ⟨l,fun t m => Classical.byContradiction fun k => n ⟨t,m.1,m.2,k⟩⟩

theorem large (h : Infinite x) (a : All x l) : False := by
  obtain ⟨t,i,d,n⟩ := h l
  exact n (a _ ⟨i,d⟩)

theorem move (x : Tm) (h : Member x t) : Avoid [] x t :=
  (reaches G h.2.recurs h.1).map fun _ _ e => ⟨e,List.not_mem_nil⟩

theorem lift (F : Tm → Tm) (s : ∀ {a b}, Step a b → Step (F a) (F b))
    (e : ∀ u, u ∉ l → F u ∉ m) (p : Avoid l x y) : Avoid m (F x) (F y) := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih => exact .cons ⟨Ray.edge (s (Ray.single h.1)),e _ h.2⟩ ih

theorem connect (a : Member x u) (b : Member x v) : Avoid [] u v :=
  move u ⟨tr G (sym G a.1) b.1,b.2⟩

def left : Tm → Tm
  | app x _ => x
  | t => t
def right : Tm → Tm
  | app _ y => y
  | t => t

theorem awayL (h : x ∉ l.map left) (y : Tm) : app x y ∉ l :=
  fun i => h (List.mem_map.mpr ⟨_,i,rfl⟩)
theorem awayR (h : y ∉ l.map right) (x : Tm) : app x y ∉ l :=
  fun i => h (List.mem_map.mpr ⟨_,i,rfl⟩)

theorem cross (s : Stable f) (i : Infinite f) (j : Infinite a) : EscapeAt (app f a) := by
  intro l
  let L := l.map left
  let R := l.map right
  obtain ⟨g,e,d,h⟩ := i L
  obtain ⟨b,v,w,k⟩ := j R
  have u : Member f g := ⟨e,d⟩
  have z : Member a b := ⟨v,w⟩
  have p := pair s u z
  refine ⟨_,p.1,p.2,awayL h b,Box L R,fun t n r m => ?_⟩
  obtain ⟨x,y,rfl,bx,by'⟩ := unpair s ⟨r,m⟩
  by_cases q : x ∈ L
  · have o : y ∉ R := fun a => n (box q a)
    exact (lift (app g) Step.appRight (fun _ _ => awayL h _) (connect z by')).trans
      (lift (app · y) Step.appLeft (fun _ _ => awayR o _) (connect u bx))
  exact (lift (app · b) Step.appLeft (fun _ _ => awayR k _) (connect u bx)).trans
    (lift (app x) Step.appRight (fun _ _ => awayL q _) (connect z by'))

theorem oneLeft (s : Stable f) (a0 : Periodic a) (c : EscapeAt f) (d : All a m) :
    EscapeAt (app f a) := by
  intro l
  obtain ⟨g,e,r,h,L,k⟩ := c (l.map left)
  have p := pair s ⟨e,r⟩ (show Member a a from ⟨refl G _,a0⟩)
  refine ⟨_,p.1,p.2,awayL h a,Box L m,fun t n i j => ?_⟩
  obtain ⟨x,y,rfl,bx,by'⟩ := unpair s ⟨i,j⟩
  have u := k x (fun b => n (box b (d _ by'))) bx.1 bx.2
  exact (lift (app g) Step.appRight (fun _ _ => awayL h _) (move a by')).trans
    (lift (app · y) Step.appLeft (fun _ j => awayL j _) u)

theorem oneRight (s : Stable f) (f0 : Periodic f) (c : EscapeAt a) (d : All f m) :
    EscapeAt (app f a) := by
  intro l
  obtain ⟨b,e,r,h,L,k⟩ := c (l.map right)
  have p := pair s (show Member f f from ⟨refl G _,f0⟩) (show Member a b from ⟨e,r⟩)
  refine ⟨_,p.1,p.2,awayR h f,Box m L,fun t n i j => ?_⟩
  obtain ⟨x,y,rfl,bx,by'⟩ := unpair s ⟨i,j⟩
  have u := k y (fun z => n (box (d _ bx) z)) by'.1 by'.2
  exact (lift (app · b) Step.appLeft (fun _ _ => awayR h _) (move f bx)).trans
    (lift (app x) Step.appRight (fun _ j => awayR j _) u)

end FrontierResearch.Ends.Root
