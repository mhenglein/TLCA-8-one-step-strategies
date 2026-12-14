import FrontierResearch.PassAvoid

/-! Avoidance for a repeatedly passed argument. Only one infinite coordinate needs a hypothesis. Two infinite coordinates need none. -/
namespace FrontierResearch.Passage
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b c f g t : Tm} {n m k i j : Nat}
open Diagonal (size ClosedAt Closed)
open Seal (put fill binder unchanged)
open Ray (stage develops)
open Root (Member)
variable {l : List Tm}

theorem finiteFrame (p : Linear k x) (s : Often k x) (f : Member x u)
    (d : ¬ Infinite x) (e : EscapeAt a) : EscapeAt (fill k a x) := by
  intro l
  obtain ⟨L,g⟩ := Root.small d
  obtain ⟨n,z⟩ := limit l
  obtain ⟨M,h⟩ := boundOutside a n
  obtain ⟨b,i,r,j,N,c⟩ := e M
  have q : Member a b := ⟨i,r⟩
  have w := combine p s f q
  have m := h b (land q) j
  have t := (independent p s (land f)).less (persist p s (land f)) b
  refine ⟨_,w.1,w.2,fun a => ?_,images k L N,fun y o cv t' => ?_⟩
  · have := z _ a
    omega
  obtain ⟨v,b',rfl,f',q'⟩ := splitMember p s ⟨cv,t'⟩
  have r' := c b' (fun j => o (image (g _ f') j)) q'.1 q'.2
  exact High.avoid ((payloadLarge (p.tail (land f)) (persist p s (land f)) m
      (between f f')).trans (innerHigh (independent p s (land f')) (above h (land q) r'))) z

theorem finitePayload (p : Linear k x) (s : Often k x) (q : Member a b)
    (d : ¬ Infinite a) (e : EscapeAt x) : EscapeAt (fill k a x) := by
  intro l
  obtain ⟨L,g⟩ := Root.small d
  obtain ⟨n,z⟩ := limit l
  obtain ⟨M,h⟩ := boundOutside x n
  obtain ⟨u,i,r,j,N,c⟩ := e M
  have f : Member x u := ⟨i,r⟩
  have w := combine p s f q
  have m := h u (land f) j
  refine ⟨_,w.1,w.2,fun a => Nat.not_lt_of_le (Nat.le_trans m (grows _ _)) (z _ a),
    images k N L,fun y o cv t => ?_⟩
  obtain ⟨v,b',rfl,f',q'⟩ := splitMember p s ⟨cv,t⟩
  have r' := c v (fun j => o (image j (g _ q'))) f'.1 f'.2
  exact High.avoid ((frameLarge (independent p s (land f)) m (between q q')).trans
    (outerHigh (above h (land f) r') k b')) z

theorem bothInfinite (p : Linear k x) (s : Often k x) (d : Infinite x) (e : Infinite a) :
    EscapeAt (fill k a x) := by
  intro l
  obtain ⟨n,z⟩ := limit l
  obtain ⟨L,g⟩ := boundOutside x n
  obtain ⟨M,h⟩ := boundOutside a n
  obtain ⟨u,i,r,j⟩ := d L
  obtain ⟨b,i',r',j'⟩ := e M
  have f : Member x u := ⟨i,r⟩
  have q : Member a b := ⟨i',r'⟩
  have w := combine p s f q
  have m := g u (land f) j
  refine ⟨_,w.1,w.2,fun a => Nat.not_lt_of_le (Nat.le_trans m (grows _ _)) (z _ a),
    images k L M,fun y o cv t => ?_⟩
  obtain ⟨v,b',rfl,f',q'⟩ := splitMember p s ⟨cv,t⟩
  by_cases small : v ∈ L
  · have big := h b' (land q') (fun i => o (image small i))
    exact High.avoid ((frameLarge (independent p s (land f)) m (between q q')).trans
      (payloadLarge (p.tail (land f)) (persist p s (land f)) big (between f f'))) z
  exact High.avoid ((payloadLarge (p.tail (land f)) (persist p s (land f)) (h b (land q) j')
    (between f f')).trans
    (frameLarge (independent p s (land f')) (g v (land f') small) (between q q'))) z

end FrontierResearch.Passage
