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
* [Boxes](FrontierResearch/Boxes.lean) checks the lower bound through substitution. [Diagonal](FrontierResearch/Diagonal.lean) uses a single numerical lambda program for all inputs. See [the coding proof](../research/claims/C005.md) for the equivalence with ordinary total recursiveness. No Lean formalization of Church's general representation theorem is claimed.

The [receipt](../results/all.json) contains 43 exact checks, the replay result and source hashes. Classical.choice occurs in the logical dependencies. No uncomputable choice is used to generate output. Each selector uses finite data, decidable tests and terminating search. The proofs give no practical time bound. The closed-only variants use the same mathematical constructions on the closed subdomain. The Lean positive statements quantify over all terms.
