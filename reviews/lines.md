# Internal review of shortest paths and finite avoidance

14 December 2026 · Independent internal AI readings · [Scope](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/112) · [Base](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/eff4884b61264c7be9796582c8fd465aefd3a2c2)

The [open problem](../research/questions/Q005.md) asks for a computable strategy. The note concerns [a sufficient condition](../research/questions/Q006.md) for that strategy. The [cycle graph](../output/pdf/contractions.pdf#page=19) has one vertex for each complete development cycle.

## Independent readings of C090

Two readers considered the argument independently. The first checked the [two-ray reduction](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/111#issuecomment-7691360080), then reconstructed the four implications. They stressed that endpoints in an infinite set of predecessors do not by themselves give a limiting ray in that set. The proof in [A043](../research/approaches/A043.md) keeps the tail there by safe serialization. The [classwise proof](../research/claims/C090.md) instead takes a limit of centred shortest paths with two fixed components.

Both readers accepted the orientation of the two lifts and the distance estimate for the last crossing. They requested explicit checks on endpoints, absorption, the empty deletion, local finiteness, the two components and the extraction. The revised note spells these out. In particular the diameter is measured between vertices of K in the original graph. The induced subgraph on K could be disconnected.

A separate discussion concerned how far a development can move a vertex from the centre. This estimate is unnecessary for C090. The period of x need not be a period of a remote periodic term y. If x has period p and there is a path of length k from x to dʲy, develop the path ℓ rounds with j+ℓ divisible by a period of y. Its start is d^ℓ(x) and its end is y. The cost to get from x to that new start is at most p−1 by reducing ℓ modulo p. Only this last step uses the centre period.

## Checks by the integrator

1. **Fixed class.** [The original reduction](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/111#issuecomment-7691360080) uses [C083](../research/claims/C083.md) globally. [C090](../research/claims/C090.md) uses [C088](../research/claims/C088.md) in a specified class. The negation of [the pair condition](../formal/FrontierResearch/BoundaryPair.lean#L15) gives one F and two eligible terms there. [Each has infinitely many predecessors](../formal/FrontierResearch/BoundaryCriterion.lean#L17). A finite periodic class has no line or ray, and the empty layer passes.
2. **The start.** Assertion 2 allows different starts for different pairs. Assertion 3 uses the same starting vertex for the two rays and one surviving source to reach both indicated positions. It does not turn pairwise intersections in a single layer into an intersection of all the sets. The implication back to (E) uses the tests for all centres and radii.
3. **Phases.** [The triangle](../formal/FrontierResearch/Triangle.lean#L126) reverses an edge up to one development. Simultaneous development lets a cycle edge start at any phase. The arrival phase need not be specified. For a path between two prescribed periodic terms, a common multiple of the endpoint periods fixes both. This is a different use of development. In particular any parallel path between any two phases of cycles at graph distance k has at least k steps.
4. **Finite deletion.** In the proof of 3 ⇒ 4, [absorption](../formal/FrontierResearch/SphereList.lean#L39) concerns just the reducts of x in F. No test for membership in the class is assumed. In 4 ⇒ 1, surviving cycles avoid the full parallel image J(F). Every [serialized edge](../formal/FrontierResearch/BoundaryStep.lean#L60) has a surviving endpoint, even a development edge. The final contradiction uses ordinary contractions throughout.
5. **Extraction.** After choosing the finite set of cycles K, work with shortest paths before deletion. Each has at least r steps on both sides of the first visit to K. The distance bound between any two visits to K is independent of r. The nested segments therefore keep the same two components on the two tails. No effective infinite choice is claimed.

## The two chains and the delayed redex

One reader proposed a third coordinate for [C091](../research/claims/C091.md). Put G(X) = λa b.X (a I) (b I). The first two developments of J are K = G(J) and H = G(K). The proposal extrapolated d(H) = G(H) and predicted that P(H,1,1) would be another fixed term.

The extrapolation fails. K is already an abstraction in H. Under the two binders, K (a I) is a redex present before development starts. By the [definition of complete development](../formal/FrontierResearch/Beta.lean#L61),

    d(H) = λa b.(λc.K ((a I) I) (c I)) (b I).

The subterm to the left of (b I) is now a lambda. In G(H) that position is occupied by an application. Direct substitution gives P(H,1,1) ↦ V(K,2,1) ↦ P(K,2,2), which is fixed. The first arrow is precisely the disputed row. A check against the project's beta definitions confirmed both equalities and the two inequalities below.

The reader recomputed both rows and withdrew the counterexample. For positive i,j the disputed development is V(K,i+1,j), precisely the third row with a = i−1 and b = j−1. The extra coordinate does not arise from iterating G.

The second reader checked all eight choices, the seven development rows including zero indices, the syntactic differences, the use of periodic projection, the distance lower bound and the paths around the square. They found no substantive error. The final text explicitly notes why the edges reverse and that both endpoints survive. On [the midpoint test](../research/approaches/A043.md#a-test-using-midpoints) they stressed the need to fix the line before varying the radius. The revised argument does so. Distance 2r follows from the defining isometry, even when considering shortest paths other than the segment of the line.

<details>
<summary>Replay the disputed instance directly against Lean 4.33.1</summary>

From the repository root run this shell block. It appends seven examples to the unchanged beta definitions in memory. These checks cover specific terms only. They do not enter the public theorem inventory.

```sh
(
  cd formal || exit 1
  {
    cat FrontierResearch/Beta.lean
    printf '\n'
    cat <<'LEAN'
open FrontierResearch.Beta Tm
local infixl:70 " ⬝ " => Tm.app

def I := lam (var 0)
def A : Nat → Tm
  | 0 => I
  | n+1 => A n ⬝ I
def W := lam (lam (lam (var 2 ⬝ var 2 ⬝ (var 1 ⬝ I) ⬝ (var 0 ⬝ I))))
def grow (X : Tm) := lam (lam (X ⬝ (var 1 ⬝ I) ⬝ (var 0 ⬝ I)))
def J := W ⬝ W
def K := grow J
def H := grow K
def M (X : Tm) (i : Nat) := lam (X ⬝ A i ⬝ (var 0 ⬝ I))
def P (X : Tm) (i j : Nat) := M X i ⬝ A j
def V (X : Tm) (i j : Nat) := lam (M X i ⬝ (var 0 ⬝ I)) ⬝ A j

example : star K = H := rfl
example : star H = lam (lam (lam (K ⬝ ((var 2 ⬝ I) ⬝ I) ⬝ (var 0 ⬝ I)) ⬝ (var 0 ⬝ I))) := rfl
example : star H ≠ grow H := by decide
example : star (P H 1 1) = V K 2 1 := rfl
example : star (P H 1 1) ≠ P H 1 1 := by decide
example : star (V K 2 1) = P K 2 2 := rfl
example : star (P K 2 2) = P K 2 2 := rfl
LEAN
  } | LEAN_NUM_THREADS=1 lean --stdin
)
```

</details>

## Direct finite check of the two tables

I checked the general proof separately from a finite implementation of parallel reduction on de Bruijn terms. With Python 3.12.5, each of the seven development formulas agreed for 0 ≤ i,j ≤ 9. At the 81 positive pairs in that range the eight cases gave the full set of parallel outcomes. For all 2,511 outcomes counted once per source the third and fourth developments agree. The fixed outcomes are exactly the predicted neighbours, including at index one. These finite checks test the formulas. Only the proof in [C091](../research/claims/C091.md) covers all indices and all terms in the class.

<details>
<summary>Reproduce the check with Python 3.12 and assertions enabled</summary>

Save the following block in a fresh temporary directory as `TLCA-8-chains.py` and run `python3.12 TLCA-8-chains.py`. It needs only the standard library. The expected output is `PASS 2511 outcomes counted once per source`.

```python
from functools import lru_cache

# Variables are de Bruijn indices. Abstractions are unary tuples.
# Applications are ordered pairs. Use only the original redexes.

def lam(t):
    return (t,)

def app(t, *args):
    for a in args:
        t = (t, a)
    return t

def red(t):
    return not isinstance(t, int) and len(t) == 2 and isinstance(t[0], tuple) and (len(t[0]) == 1)

def lift(t, d, c=0):
    if isinstance(t, int):
        return t + d if t >= c else t
    if len(t) == 1:
        return lam(lift(t[0], d, c + 1))
    return (lift(t[0], d, c), lift(t[1], d, c))

def sub(t, x, c=0):
    if isinstance(t, int):
        return lift(x, c) if t == c else t - 1 if t > c else t
    if len(t) == 1:
        return lam(sub(t[0], x, c + 1))
    return (sub(t[0], x, c), sub(t[1], x, c))

@lru_cache(None)
def parallel(t):
    if isinstance(t, int):
        return {t}
    if len(t) == 1:
        return {lam(u) for u in parallel(t[0])}
    result = set()
    for f in parallel(t[0]):
        for a in parallel(t[1]):
            result.add((f, a))
            if red(t):
                result.add(sub(f[0], a))
    return result

@lru_cache(None)
def d(t):
    if isinstance(t, int):
        return t
    if len(t) == 1:
        return lam(d(t[0]))
    if red(t):
        return sub(d(t[0][0]), d(t[1]))
    return (d(t[0]), d(t[1]))

# The terms in C091
I = lam(0)

def A(i):
    return app(I, *([I] * i))

W = lam(lam(lam(app(2, 2, (1, I), (0, I)))))
J = (W, W)
K = lam(lam(app(J, (1, I), (0, I))))
H = lam(lam(app(K, (1, I), (0, I))))

def M(X, i):
    return lam(app(X, A(i), (0, I)))

def P(X, i, j):
    return (M(X, i), A(j))

def U(X, i, j):
    return app(X, A(i), A(j))

def V(X, i, j):
    return (lam((M(X, i), (0, I))), A(j))

def T(i, j):
    return P(K, i, j)

def table(i, j):
    r = max(i - 1, 0)
    s = max(j - 1, 0)
    return {
        P(J, i, j): U(K, r, s + 1),
        P(K, i, j): P(K, r + 1, s + 1),
        P(H, i, j): V(K, r + 2, s + 1),
        U(K, i, j): P(K, r + 1, s),
        U(H, i, j): V(K, r + 2, s),
        V(J, i, j): U(K, r, s + 2),
        V(K, i, j): P(K, r + 1, s + 2),
    }

def states(i, j):
    return {
        q for r in (i - 1, i) for s in (j - 1, j) for q in [
            P(K, r, s), P(H, r, s),
            U(K, r, s + 1), U(H, r, s + 1),
            V(J, r + 1, s), V(K, r + 1, s),
            P(J, r + 1, s + 1), P(K, r + 1, s + 1),
        ]
    }

# Finite checks, including both grid boundaries
nt = 0
if not __debug__:
    raise RuntimeError('Use the ordinary Python interpreter with assertions enabled.')
for i in range(10):
    for j in range(10):
        q = table(i, j)
        assert len(q) == 7 and all((d(x) == y for x, y in q.items()))
        if not i or not j:
            continue
        t = T(i, j)
        assert d(t) == t
        ps = parallel(t)
        assert ps == states(i, j)
        nt += len(ps)
        assert all((d(d(d(x))) == d(d(d(d(x)))) for x in ps))
        fixed = {x for x in ps if x == d(x)}
        goal = {
            T(i + a, j + b) for a in [-1, 0, 1] for b in [-1, 0, 1]
            if a * b >= 0 and i + a >= 1 and j + b >= 1
        }
        assert fixed == goal, (i, j, len(fixed), len(goal))
print("PASS", nt, "outcomes counted once per source")
```

</details>

## Coverage

The [controls](../research/approaches/A043.md) separate lack of a line from lack of a common predecessor. The integer line and square grid are abstract examples. The identity chain is a lambda example without a shortest line. The [two-chain construction](../research/claims/C091.md) is a lambda example with such a line. The remaining question is whether the cycle graph of beta reduction can have a line with the required separation.

This is a supporting research note. The [proof](../results/sphere.json) and [paper](../results/sphere-paper.json) receipts cover the previous milestone through C089. They supply checked ingredients only. No additional Lean coverage, result about priority or external peer review is claimed.
