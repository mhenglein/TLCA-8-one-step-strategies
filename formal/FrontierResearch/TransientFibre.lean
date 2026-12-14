import FrontierResearch.EndSealRoot
import FrontierResearch.OriginPalette

/-! Filling a fresh variable with an inert term has finite fibres.
At a return time the same finite list bounds every possible lift. -/
namespace FrontierResearch.Transient
open Beta Tm Strategy Cofinal Protect Block Eff Ends Ends.Seal
open Diagonal (ClosedAt Closed size)
open Ends.Root (Member)
open Tail (G)
open Ray (stage develops)
open Proper (need least)

variable {x y z u v t w m : Tm} {k n i j r : Nat}

def lifts (k : Nat) : Tm → List Tm
  | var i => [var k,var i]
  | lam b => var k :: (lifts (k+1) b).map lam
  | app f a => var k :: (lifts k f).flatMap fun g => (lifts k a).map (app g)

theorem covered (h : Inert m) (e : fill k m w = x) : w ∈ lifts k x := by
  subst x
  induction w generalizing k with
  | var i =>
    by_cases b : i = k
    · subst i
      rw [fill,subst,put,if_pos rfl]
      cases m <;> exact .head _
    rw [fill,subst,put,if_neg b]
    exact .tail _ (.head _)
  | lam w ih =>
    rw [binds h]
    exact .tail _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
  | app f a ih jh =>
    exact .tail _ (List.mem_flatMap.mpr ⟨_,ih,List.mem_map.mpr ⟨_,jh,rfl⟩⟩)

theorem pull (h : Inert m) (r : G.Red x y) (b : Vacant y k m) : Vacant x k m := by
  rintro w rfl
  obtain ⟨u,e,f⟩ := liftPath h r
  obtain ⟨v,q,c⟩ := b u f.symm
  exact ⟨v,e.trans q,c⟩

theorem invariant (h : Inert m) (p : Periodic x) (a : Member x y) :
    Vacant x k m ↔ Vacant y k m :=
  ⟨pull h (reaches G p.recurs (sym G a.1)),pull h (reaches G a.2.recurs a.1)⟩

def bound (x : Tm) (k r : Nat) := (lifts k x).length * (r+1)

theorem periodicAt (h : Inert m) (p : Period x r) (e : fill k m w = x) :
    Periodic (stage w (bound x k r)) := by
  have a (i : Nat) : stage w (i*(r+1)) ∈ lifts k x :=
    covered h (k := k) (by rw [← iter (.inl h),e,Phase.back p])
  obtain ⟨i,j,g,l,b⟩ := Origin.repeatAt (lifts k x)
    (fun i => stage w (i*(r+1))) (fun i _ => a i)
  have c : i*(r+1) < j*(r+1) := Nat.mul_lt_mul_of_pos_right g (Nat.zero_lt_succ r)
  have u : i*(r+1) ≤ bound x k r :=
    Nat.mul_le_mul_right (r+1) (Nat.le_trans (Nat.le_of_lt g) l)
  obtain ⟨t,d⟩ := Nat.exists_eq_add_of_le u
  rw [d,Ray.add]
  refine ⟨j*(r+1)-i*(r+1)-1,Phase.shift ?_ t⟩
  unfold Period
  rw [← Ray.add,show i*(r+1)+(j*(r+1)-i*(r+1)-1+1) = j*(r+1) by omega]
  exact b.symm

theorem cutoff (h : Inert m) (p : Period x r) (e : fill k m w = x) :
    (∃ v, G.Red w v ∧ ClosedAt k v) ↔ ClosedAt k (stage w (bound x k r)) := by
  refine ⟨?_,fun d => ⟨_,develops _ _,d⟩⟩
  rintro ⟨v,q,c⟩
  exact within c (reaches G (periodicAt h p e).recurs
    (tr G (sym G (down G q)) (down G (develops w _))))

end FrontierResearch.Transient
