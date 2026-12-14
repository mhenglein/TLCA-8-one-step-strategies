import FrontierResearch.SeparatorLarge

/-! The local test concerns a single directed path. Apply it twice,
retaining the first target when the second path is repaired. -/
namespace FrontierResearch.Separator
open Beta Tm Cofinal Strategy Protect Block Ends
open Tail (G)
open Diagonal (size Closed)
open Sources (Many)
open Count (Caught)
open Ends.Root (Member)
open Context (High)
variable {x y z u v a b s t : Tm} {n : Nat} {d : List (Tm × Tm)}

def Pairs (x : Tm) (n : Nat) (d : List (Tm × Tm)) :=
  ∀ s t, Same G x s → Same G x t → Large n s → Large n t → Common n d s t

theorem Common.choose (m : Most x (Large n)) (c : Common n d s t)
    (e : Same G x s) :
    ∃ u, Same G x u ∧ Large n u ∧ Way n d u s ∧ Way n d u t := by
  obtain ⟨l,h⟩ := m
  obtain ⟨u,i,p,r,q⟩ := c l
  have a := tr G e (sym G (down G (red r)))
  exact ⟨u,a,h u i a p,r,q⟩

theorem remove (h : Test) (m : Most x (Large n)) (c : Cut n ((a,b)::d))
    (k : Pairs x n d) : Pairs x n ((a,b)::d) := by
  intro s t e f p q
  obtain ⟨u,i,g,r,w⟩ := (k s t e f p q).choose m e
  obtain ⟨v,_,j,l,o⟩ := (directed h c g p r).choose m i
  intro z
  obtain ⟨y,b',a',d',t'⟩ := directed h c j q ((restore l).trans w) z
  exact ⟨y,b',a',d'.trans o,t'⟩

theorem removeList (h : Test) (m : Most x (Large n)) (c : Cut n d)
    (k : Pairs x n []) : Pairs x n d := by
  induction d with
  | nil => exact k
  | cons e d ih =>
    obtain ⟨a,b⟩ := e
    exact remove h m c (ih (fun _ i => c _ (.tail _ i)))

theorem initial (x : Tm) : Pairs x 0 [] := by
  intro s t j k p q
  have r := reaches G q.2.1.recurs (tr G (sym G j) k)
  exact largePath (fun _ i => nomatch i) p
    (r.map fun _ _ e => ⟨e,Nat.zero_le _,by simp⟩)

end FrontierResearch.Separator
