import FrontierResearch.Strategy

/-! A marked argument whose reducts can never expose a head lambda. -/
namespace FrontierResearch.Boxes
open Beta Tm Strategy

def D (k : Nat) := lam (app (var (k+1)) (app (var 0) (var 0)))
def N (k : Nat) := app (D k) (D k)

def spine (k : Nat) (x : Tm) : Nat → Tm
  | 0 => x
  | i+1 => app (var k) (spine k x i)

def tail (k i : Nat) := spine k (N k) i

theorem only (k i : Nat) : steps (tail k i) = [tail k (i+1)] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change steps (app (var k) (tail k i)) = _
    simp only [steps,rootSteps,List.map_nil,List.append_nil,List.nil_append,ih]
    rfl

theorem move {k i z} (s : Step (tail k i) z) : z = tail k (i+1) := by
  have m := (mem_steps_iff_step _ _).mpr s
  rw [only] at m
  exact List.mem_singleton.mp m

theorem shiftTail (k i : Nat) : shift 1 (tail k i) = tail (k+1) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change app (var (k+1)) (shift 1 (tail k i)) = app _ _
    rw [ih]; rfl

theorem subTail {k j : Nat} (σ : Nat → Tm) (a : σ k = var j) (i : Nat) :
    subst σ (tail k i) = tail j i := by
  induction i with
  | zero => simp only [tail,spine,N,D,subst,up,a]; rfl
  | succ i ih =>
    change app (σ k) (subst σ (tail k i)) = app _ _
    rw [ih,a]; rfl

/-- At depth k the actual term is on the right. The box on the left
is a variable one index beyond the free head variable. -/
inductive Mark : Nat → Tm → Tm → Prop
  | atom {k i} : Mark k (var i) (var i)
  | hole {k i} : Mark k (var (k+1)) (tail k i)
  | ap {k u v a b} : Mark k u v → Mark k a b → Mark k (app u a) (app v b)
  | bind {k u v} : Mark (k+1) u v → Mark k (lam u) (lam v)

theorem identical (t : Tm) (k : Nat) : Mark k t t := by
  induction t generalizing k with
  | var => exact .atom
  | app _ _ ih jh => exact .ap (ih _) (jh _)
  | lam _ ih => exact .bind (ih _)

theorem Mark.rename {k u v} (h : Mark k u v) {r : Nat → Nat} {l}
    (a : r k = l) (b : r (k+1) = l+1) : Mark l (ren r u) (ren r v) := by
  induction h generalizing r l with
  | atom => exact .atom
  | @hole k i =>
    have eq : ren r (tail k i) = tail l i := by
      induction i with
      | zero => simp only [tail,spine,N,D,ren,under,a]
      | succ i ih =>
        change app (var (r k)) (ren r (tail k i)) = app _ _
        rw [a,ih]; rfl
    rw [eq,ren,b]
    exact .hole
  | ap _ _ ih jh => exact .ap (ih a b) (jh a b)
  | bind _ ih => exact .bind (ih (r := under r) (congrArg Nat.succ a) (congrArg Nat.succ b))

theorem Mark.replace {k u v} (h : Mark k u v) {σ τ : Nat → Tm} {l}
    (m : ∀ n, Mark l (σ n) (τ n)) (a : τ k = var l) (b : σ (k+1) = var (l+1)) :
    Mark l (subst σ u) (subst τ v) := by
  induction h generalizing σ τ l with
  | atom => exact m _
  | hole => rw [subst,subTail τ a,b]; exact .hole
  | ap _ _ ih jh => exact .ap (ih m a b) (jh m a b)
  | bind _ ih =>
    apply Mark.bind
    apply ih (σ := up σ) (τ := up τ)
    · intro n
      cases n with
      | zero => exact .atom
      | succ n =>
        simp only [up,shift_eq]
        exact (m n).rename (r := Nat.succ) rfl rfl
    · rw [up,a]; rfl
    · rw [up,b]; rfl

theorem atLam {k u t} (h : Mark k u (lam t)) :
    ∃ b, u = lam b ∧ Mark (k+1) b t := by
  generalize e : lam t = w at h
  cases h with
  | atom | ap => cases e
  | @hole _ i => cases i <;> cases e
  | bind h => cases e; exact ⟨_,rfl,h⟩

theorem simulate {k u v w} (h : Mark k u v) (s : Step v w) :
    ∃ t, Multi u t ∧ Mark k t w := by
  induction h generalizing w with
  | atom => cases s
  | hole => rw [move s]; exact ⟨_,.refl _,.hole⟩
  | bind _ ih =>
    cases s with
    | lam e =>
      obtain ⟨t,p,r⟩ := ih e
      exact ⟨_,p.lam,.bind r⟩
  | @ap k f g a b hf ha ih jh =>
    cases s with
    | appLeft e =>
      obtain ⟨t,p,r⟩ := ih e
      exact ⟨_,p.app (.refl _),.ap r ha⟩
    | appRight e =>
      obtain ⟨t,p,r⟩ := jh e
      exact ⟨_,(Multi.refl _).app p,.ap hf r⟩
    | root body =>
      obtain ⟨_,rfl,hb⟩ := atLam hf
      ·
        refine ⟨_,.tail (.refl _) (.root _ _),hb.replace (σ := betaSub a)
          (τ := betaSub b) ?_ rfl rfl⟩
        intro n
        cases n with
        | zero => exact ha
        | succ => exact .atom


theorem simPath {k u v w} (h : Mark k u v) (s : Multi v w) :
    ∃ t, Multi u t ∧ Mark k t w := by
  induction s with
  | refl => exact ⟨_,.refl _,h⟩
  | tail _ e ih =>
    obtain ⟨t,p,r⟩ := ih
    obtain ⟨z,q,l⟩ := simulate r e
    exact ⟨z,trans p q,l⟩

theorem atVar {k u i} (h : Mark k u (var i)) : u = var i := by
  generalize e : var i = w at h
  cases h with
  | atom => rfl
  | @hole _ j => cases j <;> cases e
  | ap | bind => cases e

theorem atApp {k u x y} (h : Mark k u (app x y)) :
    u = var (k+1) ∨ ∃ a b, u = app a b ∧ Mark k a x ∧ Mark k b y := by
  generalize e : app x y = w at h
  cases h with
  | hole => exact .inl rfl
  | ap f g => cases e; exact .inr ⟨_,_,rfl,f,g⟩
  | bind | atom => cases e

theorem neutral {k u i x} (h : Mark k u (app (var i) x)) (ne : i ≠ k) :
    ∃ t, u = app (var i) t ∧ Mark k t x := by
  generalize e : app (var i) x = w at h
  cases h with
  | @hole _ j =>
    cases j with
    | zero => cases e
    | succ => cases e; exact (ne rfl).elim
  | ap f g => cases e; rw [atVar f]; exact ⟨_,rfl,g⟩
  | atom | bind => cases e

theorem onD {u} (h : Mark 0 u (D 0)) : u = D 0 := by
  obtain ⟨t,rfl,hb⟩ := atLam h
  have core : ∀ {v}, Mark 1 v (app (var 1) (app (var 0) (var 0))) →
      v = app (var 1) (app (var 0) (var 0)) := by
    intro v h
    generalize e : app (var 1) (app (var 0) (var 0)) = w at h
    cases h with
    | @hole _ i =>
      cases i with
      | zero => cases e
      | succ i => cases i <;> cases e
    | ap f g =>
      cases e
      obtain ⟨_,rfl,m⟩ := neutral g (by decide)
      rw [atVar f,atVar m]
    | atom | bind => cases e
  exact congrArg Tm.lam (core hb)

theorem shape {u i} (h : Mark 0 u (tail 0 i)) :
    u = tail 0 i ∨ ∃ j, j ≤ i ∧ u = spine 0 (var 1) j := by
  induction i generalizing u with
  | zero =>
    rcases atApp h with rfl | ⟨a,b,rfl,ha,hb⟩
    · exact .inr ⟨0,Nat.le_refl _,rfl⟩
    · rw [onD ha,onD hb]; exact .inl rfl
  | succ i ih =>
    rcases atApp h with rfl | ⟨a,b,rfl,ha,hb⟩
    · exact .inr ⟨0,Nat.zero_le _,rfl⟩
    · rw [atVar ha]
      rcases ih hb with rfl | ⟨j,le,rfl⟩
      · exact .inl rfl
      · exact .inr ⟨j+1,Nat.succ_le_succ le,rfl⟩


theorem reduct {k i x} (h : Multi (tail k i) x) : ∃ j, x = tail k j := by
  induction h with
  | refl => exact ⟨_,rfl⟩
  | tail _ e ih =>
    obtain ⟨j,rfl⟩ := ih
    exact ⟨_,move e⟩

theorem noSteps (i : Nat) : steps (spine 0 (var 1) i) = [] := by
  induction i with
  | zero => rfl
  | succ i ih => simp [spine,steps,rootSteps,ih]

theorem normal {i t} (h : Multi (spine 0 (var 1) i) t) :
    t = spine 0 (var 1) i := by
  induction h with
  | refl => rfl
  | tail _ e ih =>
    have m := (mem_steps_iff_step _ _).mpr e
    rw [ih,noSteps] at m
    contradiction

theorem unique {t n} (a : Multi t (spine 0 (var 1) n)) {z} (b : Multi t z) :
    Multi z (spine 0 (var 1) n) := by
  obtain ⟨w,p,q⟩ := betaSystem.join (u := t) (x := z) (y := spine 0 (var 1) n)
    (toPath b) (toPath a)
  exact normal (ofPath q) ▸ ofPath p

theorem same {i j} (h : spine 0 (var 1) i = spine 0 (var 1) j) : i = j := by
  induction i generalizing j with
  | zero => cases j with
    | zero => rfl
    | succ => cases h
  | succ i ih =>
    cases j with
    | zero => cases h
    | succ j => exact congrArg Nat.succ (ih (Tm.app.inj h).2)

/-- No provenance assumption on syntactic copies of the tail. If all boxes
vanish, the projection equals the actual reduct, incompatible with normality. -/
theorem bound {U n i} (a : Multi (app (app U (var 0)) (var 1)) (spine 0 (var 1) n))
    (b : Multi (app (app U (var 0)) (N 0)) (tail 0 i)) : n ≤ i := by
  have h : Mark 0 (app (app U (var 0)) (var 1)) (app (app U (var 0)) (N 0)) :=
    .ap (.ap (identical _ _) .atom) (.hole (i := 0))
  obtain ⟨t,p,m⟩ := simPath h b
  have q := unique a p
  rcases shape m with rfl | ⟨j,le,rfl⟩
  · obtain ⟨k,e⟩ := reduct q
    have contra := noSteps n
    rw [e,only] at contra
    contradiction
  · exact same (normal q) ▸ le

end FrontierResearch.Boxes
