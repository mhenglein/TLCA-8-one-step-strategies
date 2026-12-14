import FrontierResearch.LayersGeoRows

/-! A uniform bound on the number of row observations contradicts the
arbitrarily many separated middle rows of a fork with no common source. -/
namespace FrontierResearch.Layers.Geo
open Beta Cofinal Strategy Protect Block Ends
open Tail (G)
open Ray (stage)
open Sources (Many Pred)
open Boundary (image)
open Context (Span)
open Sync (Near)
variable {x y z t s u v a b : Tm} {i j n m c : Nat} {l d : List Tm}
variable {w : Nat → Nat → Tm}

theorem size_eq (t : Tm) : nodes t = Diagonal.size t := by
  induction t with
  | var => rfl
  | lam _ ih => rw [nodes,Diagonal.size,ih]
  | app _ _ ih jh => rw [nodes,Diagonal.size,ih,jh]

/-- The grid corner is itself a reduct of x by periodicity. Thus the
same finite support controls small cells in grids of all lengths. -/
theorem small (g : Grid w n a b) (ha : Ring x n a) (K : Nat)
    (h : nodes (w i j) < K) : w i j ∈ Context.terms (Proper.need x) K := by
  have e := tr G (down G (Sphere.reduct ha.inside))
    (sym G (down G (across g (Nat.zero_le n)).red))
  have z := reaches G (g.periodic 0 (Nat.zero_le n)).recurs e
  have h₁ := (fromZero (fun k => g.hori k 0) i).red
  have h₂ := (fromZero (g.vert i) j).red
  have scope := Seal.within ((Proper.least x _).mpr (Nat.le_refl _))
    ((z.trans h₁).trans h₂)
  rw [size_eq] at h
  exact Context.bounded scope (Nat.le_of_lt h)

theorem uniform (l : List Tm) (c : Nat) (B : Tm → Nat) :
    ∃ D, ∀ z, Periodic z → (∃ t ∈ image l, Near c z t) → B z ≤ D := by
  obtain ⟨f,h⟩ := Sync.far (image l) c
  have limit : ∃ D, ∀ z ∈ f, B z ≤ D := by
    clear h
    induction f with
    | nil => exact ⟨0,by simp⟩
    | cons u f ih =>
      obtain ⟨D,p⟩ := ih
      refine ⟨B u + D,fun z e => ?_⟩
      rcases List.mem_cons.mp e with rfl|i
      · omega
      have := p _ i
      omega
  obtain ⟨D,p⟩ := limit
  refine ⟨D,?_⟩
  rintro z q ⟨t,i,e⟩
  exact p z (Classical.byContradiction fun j => h z j q t i e)

def row (c i : Nat) := c+1+i*(2*c+1)
def lengthFor (c D : Nat) := row c D + c+1

theorem rowMono (c : Nat) (h : i ≤ j) : row c i ≤ row c j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right (2*c+1) h) (c+1)

theorem gap (c : Nat) (h : i < j) : row c i + 2*c < row c j := by
  have e := rowMono c (show i+1 ≤ j from h)
  rw [row,Nat.succ_mul] at e
  unfold row at *
  omega

theorem pigeonhole {D : Nat} (key : Nat → Nat) (h : ∀ k, key k < D) (c : Nat) :
    ∃ i j, i < j ∧ j ≤ D ∧ key (row c i) = key (row c j) := by
  let l := (List.range D).map Tm.var
  have le : l.length = D := by simp [l]
  obtain ⟨i,j,e,f,a⟩ := Phase.collision l (fun k => Tm.var (key (row c k)))
    (fun k _ => List.mem_map.mpr ⟨_,List.mem_range.mpr (h _),rfl⟩)
  exact ⟨i,j,e,le ▸ f,Tm.var.inj a⟩

/-- A small cell in one of two equal rows would have to be close
to both row indices. The indices are chosen farther apart than that. -/
theorem different {K D : Nat} (g : Grid w (lengthFor c D) a b)
    (sep : Separated l a b) (ha : Ring x (lengthFor c D) a)
    (hb : Ring x (lengthFor c D) b) (pb : Periodic b)
    (lim : ∀ u ∈ image l, Diagonal.size u < K)
    (p : Bounded x c (image l ++ Context.terms (Proper.need x) K))
    (few : FewRows w K D) : False := by
  obtain ⟨key,h,e⟩ := few
  obtain ⟨i,j,lt,bound,same⟩ := pigeonhole key h c
  have u := rowMono c (Nat.le_trans (Nat.le_of_lt lt) bound)
  have v := rowMono c bound
  have m : Bounded x c (image l) := subset p (fun _ i => List.mem_append.mpr (.inl i))
  have lo : c < row c i := by unfold row; omega
  have hi : row c i+c < lengthFor c D := by unfold lengthFor; omega
  obtain ⟨k,bk,hit⟩ := rowHit g sep ha hb pb m lo hi
  have first : nodes (w (row c i) k) < K := by rw [size_eq]; exact lim _ hit
  have second : nodes (w (row c j) k) < K := by
    have eq := e _ _ same k
    omega
  have left := (band g ha hb p (by omega : row c i ≤ lengthFor c D) bk
    (List.mem_append.mpr (.inl hit))).2
  have right := (band g ha hb p (by unfold lengthFor; omega : row c j ≤ lengthFor c D) bk
    (List.mem_append.mpr (.inr (small g ha K second)))).1
  have := gap c lt
  omega

end FrontierResearch.Layers.Geo

namespace FrontierResearch.Layers
open Beta Cofinal Strategy Protect Block Ends Geo
open Tail (G)

/-- From finite observations on commuting grids to ordinary single-step
avoidance at both endpoints of every eligible pair. -/
theorem ofGrids (h : Grids) : Ends.EscapeCondition := by
  obtain ⟨B,build⟩ := h
  apply Boundary.criterion.mpr
  intro x l s t hs ht
  apply Classical.byContradiction
  intro missing
  have ps := hs.2.2.1
  obtain ⟨K,lim⟩ := Context.limit (Boundary.image l)
  obtain ⟨c,p⟩ := bounded ps (Boundary.image l ++ Context.terms (Proper.need s) K)
  have m : Bounded s c (Boundary.image l) := subset p (fun _ i => List.mem_append.mpr (.inl i))
  obtain ⟨D,u⟩ := uniform l c (fun z => B z K)
  let n := lengthFor c D
  have big : c < n := by unfold n lengthFor; omega
  obtain ⟨a,pa,ha⟩ := onRing ps m big (refl G _) hs.2.2.2.many
  obtain ⟨b,pb,hb⟩ := onRing ps m big (tr G (sym G hs.1) ht.1) ht.2.2.2.many
  have sep : Separated l a b := fun z q o r v =>
    missing ⟨z,⟨q,o,pa.2.2.1,r.trans pa.2.2.2⟩,q,o,pb.2.2.1,v.trans pb.2.2.2⟩
  obtain ⟨w,g,key,hk,e⟩ := build s a b n K ps pa.1 pb.1 ha.inside hb.inside
  have bound := u _ (g.periodic 0 (Nat.zero_le _)) (corner g sep ha hb m)
  exact different g sep ha hb pb.1 lim p
    ⟨key,fun i => Nat.lt_of_lt_of_le (hk i) bound,e⟩

end FrontierResearch.Layers
