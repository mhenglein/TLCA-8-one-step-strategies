import FrontierResearch.NamesCertificate

/-! The first report from a class has priority. A tie goes to an
original name. All finite reports from a class give the same set. -/
namespace FrontierResearch.Names
open Beta Tm Strategy Cofinal Protect Block Eff Anchors
open Tail (G dev)
open Ray (stage targets develops)
open Ends (Infinite EscapeAt)
open Ends.Root (Member Stable)

variable {x y z u v t g f b : Tm} {A : Tm → Prop} {l m : List Tm} {i j : Nat}

def root : Tm → Bool
  | app (lam _) _ => true
  | _ => false

def Roots (A : Tm → Prop) := ∀ t, A t → Periodic t ∧ root t = true

def Initial (A : Tm → Prop) :=
  ∀ x, Periodic x → root x = true → Infinite x → ¬ EscapeAt x → Listed A x

def MinRoot (l : List Tm) (t : Tm) :=
  t ∈ l ∧ root t = true ∧ ∀ u ∈ l, root u = true → code t ≤ code u

theorem smallest (m : x ∈ l) (r : root x = true) : ∃ t, MinRoot l t := by
  induction l generalizing x with
  | nil => exact (List.not_mem_nil m).elim
  | cons y l ih =>
    by_cases b : ∃ v ∈ l, root v = true
    · obtain ⟨v,i,j⟩ := b
      obtain ⟨t,k,d,a⟩ := ih i j
      by_cases e : root y = true ∧ code y ≤ code t
      · refine ⟨y,.head _,e.1,fun u g h => ?_⟩
        rcases List.mem_cons.mp g with rfl|q
        · exact Nat.le_refl _
        exact Nat.le_trans e.2 (a _ q h)
      refine ⟨t,.tail _ k,d,fun u g h => ?_⟩
      rcases List.mem_cons.mp g with rfl|q
      · exact Nat.le_of_not_ge fun z => e ⟨h,z⟩
      exact a u q h
    have eq := (List.mem_cons.mp m).resolve_right fun j => b ⟨x,j,r⟩
    subst x
    refine ⟨y,.head _,r,fun u i j => ?_⟩
    rw [(List.mem_cons.mp i).resolve_right fun k => b ⟨_,k,j⟩]
    exact Nat.le_refl _

def Report (l : List Tm) (i : Nat) :=
  l ∈ syntaxCover.lists.atDepth i ∧ (test l).test i = true

theorem report (p : Periodic x) (f : ¬ Infinite x) :
    ∃ i l, x ∈ l ∧ Report l i := by
  obtain ⟨l,m,c⟩ := existsList p f
  obtain ⟨n,a⟩ := syntaxCover.lists.full l
  obtain ⟨j,h⟩ := (test l).full c
  exact ⟨n+j,l,m,a _ (by omega),h _ (by omega)⟩

theorem members (h : Report l i) (m : x ∈ l) : ∀ t, t ∈ l ↔ Member x t :=
  exactList ((test l).sound _ h.2) m

variable (d : Recognizer A)

def Early (t : Tm) := ∃ k, (d.check t).test k = true ∧
  ∀ n ∈ List.range k, ∀ s ∈ syntaxCover.lists.atDepth n, (test s).test n = true → t ∉ s

def Late (t : Tm) := ∃ i l, Report l i ∧ MinRoot l t ∧
  ∀ v ∈ l, ∀ j ∈ List.range (i+1), (d.check v).test j = false

def Merge (t : Tm) := Early d t ∨ Late d t

variable {d}

theorem original (e : Early d t) : A t :=
  let ⟨k,f,_⟩ := e; (d.check t).sound k f

theorem mergedRoots (a : Roots A) (d : Recognizer A) : Roots (Merge d) := by
  rintro t (e|⟨i,l,f,g,_⟩)
  · exact a _ (original e)
  exact ⟨((members f g.1 _).mp g.1).2,g.2.1⟩

theorem separate (p : Periodic x) (e : Early d x) (b : Late d y) (s : Same G x y) :
    False := by
  obtain ⟨k,a,c⟩ := e
  obtain ⟨i,l,h,m,n⟩ := b
  have u := (members h m.1 x).mpr ⟨sym G s,p⟩
  by_cases j : i < k
  · exact c _ (List.mem_range.mpr j) _ h.1 h.2 u
  exact Bool.noConfusion (a.symm.trans (n x u k (List.mem_range.mpr (by omega))))

theorem mergedUnique (c : Unique A) (d : Recognizer A) : Unique (Merge d) := by
  rintro x y p q (ex|lx) (ey|ly) s
  · exact c _ _ p q (original ex) (original ey) s
  · exact (separate p ex ly s).elim
  · exact (separate q ey lx (sym G s)).elim
  obtain ⟨i,l,h,b,_⟩ := lx
  obtain ⟨j,m,k,f,_⟩ := ly
  exact Numbered.inj (Nat.le_antisymm
    (b.2.2 y ((members h b.1 _).mpr ⟨s,q⟩) f.2.1)
    (f.2.2 x ((members k f.1 _).mpr ⟨sym G s,p⟩) b.2.1))

end FrontierResearch.Names
