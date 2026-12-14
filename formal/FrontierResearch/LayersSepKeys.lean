import FrontierResearch.LayersEval

/-! Keys depend only on the syntax tree and the size cap. At an
application each side records its answers for all pairs of incoming keys
on the other side. Only a Boolean and a capped size cross between sides. -/
namespace FrontierResearch.Layers.Sep

abbrev Reply (K : Nat) := Bool × Amt K
abbrev Combine (K : Nat) (U V : Type) := U × V × (U → V → Reply K)

def Key (K : Nat) : Beta.Tm → Type
  | .var _ => Amt K
  | .lam b => Key K b
  | .app f a => Combine K (Key K f) (Key K a)

/-- List lengths count even duplicate entries. This bound is uniform over
all link markings and all local interpretations. -/
def bound : Beta.Tm → Nat → Nat
  | .var _, K => K+1
  | .lam b, K => bound b K
  | .app f a, K =>
    let u := bound f K
    let v := bound a K
    u * (v * ((2 * (K+1)) ^ v) ^ u)

def Listed (X : Type) (n : Nat) := ∃ xs : List X, xs.length = n ∧ ∀ x, x ∈ xs

variable {X Y Z : Type} {n m : Nat}

theorem lengthPairs (xs : List X) (ys : List Y) (f : X → Y → Z) :
    (xs.flatMap fun x => ys.map (f x)).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

theorem Listed.pair (hx : Listed X n) (hy : Listed Y m) : Listed (X × Y) (n*m) := by
  obtain ⟨xs,rfl,u⟩ := hx
  obtain ⟨ys,rfl,v⟩ := hy
  refine ⟨xs.flatMap fun x => ys.map (Prod.mk x),lengthPairs xs ys Prod.mk,?_⟩
  rintro ⟨x,y⟩
  exact List.mem_flatMap.mpr ⟨x,u x,List.mem_map.mpr ⟨y,v y,rfl⟩⟩

theorem Listed.functions (hx : Listed X n) (hy : Listed Y m) (d : Y) :
    Listed (X → Y) (m^n) := by
  classical
  obtain ⟨xs,rfl,u⟩ := hx
  obtain ⟨ys,rfl,v⟩ := hy
  have covers (l : List X) : ∃ fs : List (X → Y),
      fs.length = ys.length ^ l.length ∧ ∀ f : X → Y, ∃ g ∈ fs, ∀ x ∈ l, g x = f x := by
    induction l with
    | nil => exact ⟨[fun _ => d],by simp,fun _ => ⟨_,.head _,by simp⟩⟩
    | cons a l ih =>
      obtain ⟨fs,c,k⟩ := ih
      let set (g : X → Y) (b : Y) (x : X) := if x = a then b else g x
      refine ⟨fs.flatMap fun g => ys.map (set g),?_,fun f => ?_⟩
      · rw [lengthPairs,c,List.length_cons,Nat.pow_succ]
      obtain ⟨g,h,r⟩ := k f
      refine ⟨set g (f a),List.mem_flatMap.mpr ⟨g,h,List.mem_map.mpr
        ⟨f a,v _,rfl⟩⟩,fun x m => ?_⟩
      by_cases e : x = a
      · simp [set,e]
      exact (if_neg e).trans (r x ((List.mem_cons.mp m).resolve_left e))
  obtain ⟨fs,e,h⟩ := covers xs
  refine ⟨fs,e,fun f => ?_⟩
  obtain ⟨g,i,k⟩ := h f
  have e : g = f := funext fun x => k x (u x)
  exact e ▸ i

theorem amounts (K : Nat) : Listed (Amt K) (K+1) :=
  ⟨List.finRange (K+1),by simp,by simp⟩

theorem keys (K : Nat) (t : Beta.Tm) : Listed (Key K t) (bound t K) := by
  induction t with
  | var => exact amounts K
  | lam _ h => exact h
  | app _ _ f a =>
    have b : Listed Bool 2 := ⟨[false,true],rfl,by intro x; cases x <;> simp⟩
    let d : Reply K := (false, cap K 0)
    exact f.pair (a.pair (f.functions (a.functions (b.pair (amounts K)) d) (fun _ => d)))

theorem numbered (t : Beta.Tm) (K : Nat) :
    ∃ k : Key K t → Nat, (∀ x, k x < bound t K) ∧
      ∀ x y, k x = k y → x = y := by
  obtain ⟨l,len,mem⟩ := keys K t
  have h (x : Key K t) : ∃ i, ∃ p : i < l.length, l[i] = x :=
    List.mem_iff_getElem.mp (mem x)
  refine ⟨fun x => Classical.choose (h x),fun x => len ▸ (Classical.choose_spec (h x)).choose,?_⟩
  intro x y e
  obtain ⟨_,a⟩ := Classical.choose_spec (h x)
  obtain ⟨_,b⟩ := Classical.choose_spec (h y)
  exact a.symm.trans ((by congr 1 : l[(h x).choose] = l[(h y).choose]).trans b)

end FrontierResearch.Layers.Sep
