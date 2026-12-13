# Check all four statements

With Lean 4.33.1 and Python 3 installed, run from the repository root.

```sh
./formal/check.sh
```

The script copies source to a new temporary directory, compiles with warnings as errors, checks the [exact axiom inventory](audit.json) and runs `leanchecker --fresh`. There are no external Lean libraries. CI also runs [the Lake check](../scripts/check_formal.py).

## Read the result

[Strategy.A, oneStep and cofinal](FrontierResearch/Strategy.lean) solve the first statement on all untyped terms. Unbound de Bruijn indices represent free variables. [Step](FrontierResearch/Beta.lean) is exactly one contextual contraction. Multi is its reflexive transitive closure. The proofs cover self-steps, normal inputs and reductions beneath abstractions.

* [Triangle](FrontierResearch/Triangle.lean) proves parallel substitution compatibility and the triangle property. Strategy.project derives the projection to a later complete development directly by induction.
* [Cofinal](FrontierResearch/Cofinal.lean) gives the general finite extension proof. System.install works backwards from a witness. The first hit of the target cone can end the route, and a repeated vertex reuses the installed suffix. System.preserve certifies **all** new keys. System.emptyCase treats the empty path separately.
* Probe.seek increments a natural number until a finite test succeeds. Classical choice provides a bound in its erased termination proof. It supplies no runtime value. System.chooseStep recomputes a finite series of tables on input x. Each level processes a finite list covering more terms. The executable witness is a proof of computability by algorithm, with no formal compiler-to-Turing-machine translation. Exhaustive enumeration is very expensive.
* [Controls](FrontierResearch/Controls.lean) derives the forced exit on the paper's example and executes the search on a small graph. [Residual](FrontierResearch/Residual.lean) follows marks through substitution and proves that forgetting marks yields a real step. It exhibits nested copies, capture avoidance, erasure and self-contraction. These tests are separate from the general proof.

## Other three results

[FrontierResearch.lean](FrontierResearch.lean) states all four results together. No confluence, termination or inhabitance premise is required from the caller.

* [Chains](FrontierResearch/Chains.lean) verifies a finite search preserving the head with least rank. [Enumeration](FrontierResearch/Enumeration.lean) gives the expansion context and E. Each call replays the stages until its own successor is assigned.
* [RedirectCore](FrontierResearch/RedirectCore.lean) bounds the omitted prefix. [Joining](FrontierResearch/Joining.lean) checks finite certificates with increasing syntax and path bounds. Its C returns an immediate certified reduct or E. The two Multi proofs are independent of the two iterate equalities.
* [Strengthening](FrontierResearch/Strengthening.lean) proves the cofinality criterion and finite meetings. [Closed](FrontierResearch/Closed.lean) proves the unrestricted E and C can leave the closed terms. It constructs a second enumeration and joining strategy. `Joining.meet` and `Joining.Domain.finite` serve both domains.
* [Boxes](FrontierResearch/Boxes.lean) verifies the size inequality through substitution. [Diagonal.growsPast](FrontierResearch/Diagonal.lean) turns any successful numerical computation into a pair of closed terms whose common reducts are all larger than its answer.

## The numerical interface

Start with [noTotalSelector](FrontierResearch.lean). The algorithm is one finite binary program. Its output on the two codes must equal the code of H(x,y) for every pair. Only the common-reduct condition requires convertibility. [TreeCode](FrontierResearch/TreeCode.lean) proves that every natural number names exactly one term. [Encoding](FrontierResearch/Encoding.lean) proves a stronger result for any coding with recursive constructors for abstraction and application and a recursive size bound. No change-of-coding assumption enters the proof.

1. [RecursiveCode](FrontierResearch/RecursiveCode.lean) defines Kleene programs and proves determinism and the exact minimization rule. The composition arguments are a finite tuple indexed by `Fin k`.
2. [Numerals](FrontierResearch/Numerals.lean) verifies successor, predecessor on successors and conditional branching. [RecursiveTerms](FrontierResearch/RecursiveTerms.lean) implements abstraction and a recursive call using self-application.
3. [RecursiveCompiler](FrontierResearch/RecursiveCompiler.lean) proves that every defined run reduces to the correct numeral after translation. No reflection of divergence is claimed. See [the proof](../research/claims/C008.md) and [controls](FrontierResearch/RecursiveControls.lean).
4. [Bounds](FrontierResearch/Bounds.lean) independently specializes the earlier template interface via the same representation theorem. It includes the [closed-subtype result](../research/claims/C007.md). The direct arithmetic proof does not depend on that specialization.

The [receipt](../results/strengthened.json) records the proof revision, all 29 checked file hashes and the 107 exact inventories. The arithmetic impossibility theorem `noTotalSelector` uses `propext` and `Quot.sound`. Other proofs, including the positive search results, also use `Classical.choice`. Its role is in proofs. It supplies no runtime output. We give no automatic translation of arbitrary Lean programs into recursive codes.
