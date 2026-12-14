import FrontierResearch.LayersControls

/-! Compute one periodic source for the whole tail beyond a computable
parallel radius. A zero cutoff marks an invalid period proposal. -/
namespace FrontierResearch.Layers.Certificate
open Beta Cofinal Strategy Protect Block Ends Eff
open Tail (G)
open Sphere (layer region routes)
variable {x s t : Tm} {k n d : Nat}

def serves (x : Tm) (k n d : Nat) (s : Tm) :=
  (List.range (d+1)).any fun j =>
    decide (layer x k (n+j+1) ⊆ routes (region x n) s d)

def get (x : Tm) (k n : Nat) : Nat × Option Tm :=
  if decide (Ray.stage x (k+1) = x) then
    let d := Search.first x k n
    (n+d+1, (layer x k n).find? (serves x k n d))
  else (0,none)

theorem invalid (h : ¬ Period x k) : get x k n = (0,none) := by
  unfold Period at h
  simp [get,h]

theorem valid (p : Period x k) :
    get x k n = (n+Search.first x k n+1,
      (layer x k n).find? (serves x k n (Search.first x k n))) := by
  unfold Period at p
  simp [get,p]

theorem later (p : Period x k) : n < (get x k n).1 := by
  rw [valid p]
  change n < n + Search.first x k n + 1
  omega

/-- If the successful trial has an empty outer layer, every member of
the inner layer qualifies, even with zero fuel for the paths. -/
theorem empty (p : Period x k) : (get x k n).2 = none ↔ layer x k n = [] := by
  rw [valid p]
  change (layer x k n).find? _ = none ↔ _
  refine ⟨fun h => ?_,fun h => by rw [h]; rfl⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro u i
  have q := List.find?_eq_none.mp h
  obtain ⟨_,a⟩ := Bool.and_eq_true_iff.mp (Search.least x k n p).1
  obtain ⟨j,r,b⟩ := List.any_eq_true.mp a
  rcases Bool.or_eq_true_iff.mp b with e|e
  · apply q u i
    exact List.any_eq_true.mpr ⟨j,r,decide_eq_true
      ((of_decide_eq_true e : layer x k (n+j+1) = []).symm ▸ List.nil_subset _)⟩
  obtain ⟨v,f,g⟩ := List.any_eq_true.mp e
  exact q v f (List.any_eq_true.mpr ⟨j,r,g⟩)

/-- In the empty case there are no periodic targets outside even the
deleted ball. This implication uses periodic paths, not arbitrary paths. -/
theorem exhausted (p : Period x k) (h : (get x k n).2 = none)
    (e : Same G x t) (q : Periodic t) : t ∈ region x n := by
  have a := (empty p).mp h
  exact (Sphere.last (P := fun _ => False) p (Phase.exactPath ⟨_,p⟩ q e)
    (.inl (Sphere.center x n)) (by simp [a]) (fun _ _ z => z.elim)).resolve_right id

/-- One returned start serves *every* periodic target of the class
beyond the reported ball. Paths avoid the deletion at both ends. -/
theorem covers (p : Period x k) (h : (get x k n).2 = some s) :
    s ∈ layer x k n ∧ s ∉ region x n ∧
    ∀ t, Same G x t → Periodic t → t ∉ region x (get x k n).1 →
      t ∉ region x n ∧ Avoid (region x n) s t := by
  rw [valid p] at h ⊢
  have i := List.mem_of_find?_eq_some h
  refine ⟨i,((Sphere.exactLayer p).mp i).2.1,?_⟩
  intro t e q o
  let d := Search.first x k n
  change t ∉ region x (n+d+1) at o
  have on : serves x k n d s = true := List.find?_some h
  obtain ⟨j,r,b⟩ := List.any_eq_true.mp on
  have jle : j < d+1 := List.mem_range.mp r
  have w : layer x k (n+j+1) ⊆ routes (region x n) s d := of_decide_eq_true b
  have step (v u) (a : Avoid (region x n) s v) (g : Par v u)
      (f : u ∉ region x (n+j+1)) : Avoid (region x n) s u :=
    a.trans (Boundary.serial g (fun z => f (Sphere.grow (by omega : n+1 ≤ n+j+1) z)))
  have path := Sphere.last (P := Avoid (region x n) s) p (Phase.exactPath ⟨_,p⟩ q e)
    (.inl (Sphere.center x (n+j+1))) (fun _ v => Sphere.routeSound (w v)) step
  exact ⟨fun u => o (Sphere.grow (by omega : n ≤ n+d+1) u),
    path.resolve_left (fun u => o (Sphere.grow (by omega : n+j+1 ≤ n+d+1) u))⟩

def result (z : Search.Input) := get z.1 z.2.1 z.2.2

theorem computed : C (code (α := Search.Input)) result := by
  have h := C.id Search.Input
  have x := h.fst
  have k := h.snd.fst
  have n := h.snd.snd
  have d := Search.computed
  apply (Phase.returnsCode x k).cond _ (C.const _ (0,none))
  apply (n.add d).succ.pair
  apply (Sphere.layerCode x k n).find? (g := fun i => serves i.1 i.2.1 i.2.2 (Search.result i))
  apply (d.succ.range.carry Tm).any (g := fun z j => decide
    (layer z.1.1 z.1.2.1 (z.1.2.2+j+1) ⊆ routes (region z.1.1 z.1.2.2) z.2 (Search.result z.1)))
  have b := Sphere.layerCode ((x.carry Tm).carry Nat) ((k.carry Tm).carry Nat)
    (((n.carry Tm).carry Nat).add (C.arg _ Nat)).succ
  exact b.subset ((Sphere.routesCode ((Sphere.regionCode x n).carry Tm) (C.arg _ Tm)
    (d.carry Tm)).carry Nat)

theorem total : ∃ p : Recursive.Code 1, (∀ n, ∃ v, Recursive.run p (fun _ => n) v) ∧
    ∀ z : Search.Input, Recursive.run p (fun _ => code z) (code (result z)) := by
  obtain ⟨p,e⟩ := computed
  refine ⟨p,fun n => ?_,e⟩
  obtain ⟨i,j,rfl⟩ := TreeCode.pairOnto n
  obtain ⟨x,rfl⟩ := TreeCode.onto i
  obtain ⟨k,r,rfl⟩ := TreeCode.pairOnto j
  exact ⟨_,e (x,k,r)⟩

/-- On the infinite identity chain the chosen term and the reported
cutoff are explicit, even for nonminimal proposed periods. -/
theorem chain (k n : Nat) :
    get (Block.point 0) k n = (n+3,some (Block.point (n+1))) := by
  have p : Period (Block.point 0) k := Sphere.stays _ _
  apply Prod.ext
  · rw [valid p,Layers.chain]
  · cases h : (get (Block.point 0) k n).2 with
    | none =>
      have i : Block.point (n+1) ∈ layer (Block.point 0) k n := Sphere.chainLayer.mpr rfl
      rw [(empty p).mp h] at i
      exact (List.not_mem_nil i).elim
    | some s => exact congrArg some (Sphere.chainLayer.mp (covers p h).1)

#guard get (.var 0) 0 0 == (1,none)
#guard get (.app Clock.I Clock.I) 0 3 == (0,none)

end FrontierResearch.Layers.Certificate
