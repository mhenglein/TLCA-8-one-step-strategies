# TLCA 8 · Effective one-step strategies

**Do Statman’s four results for combinatory logic hold in untyped lambda calculus?** Yes, under the step rules in [Statman’s 1996 report](sources/README.md). Lean checks all four answers. The stronger question of joining by contractions alone remains open here.

[Read the main PDF](output/pdf/one-step.pdf) · [Editable LaTeX](paper/one-step.tex) · [All LaTeX sources (ZIP)](https://raw.githubusercontent.com/mhenglein/TLCA-8-one-step-strategies/main/output/latex/TLCA-8-sources.zip) · [Lean proof](formal/FrontierResearch.lean) · [Original question](https://tlca.di.unito.it/opltlca/problem8.pdf)

A strategy sees only the current term. It must be a total recursive function, so it halts on every input. A beta contraction substitutes an argument into a function body at one position. An expansion reverses one such step.

| [Original question](research/problem.md) | Answer |
|---|---|
| Can one contraction at a time catch up with every reduct? | [Yes](research/claims/C002.md). From each start the orbit eventually reaches a reduct of any chosen reduct. Normal forms stay fixed. |
| Can two orbits meet at a common reduct of any convertible inputs? | [Yes](research/claims/C003.md). Each call may contract or expand. The two orbits may take different numbers of steps. |
| Can one orbit visit an entire conversion class? | [Yes](research/claims/C004.md). Each class has a suitable starting term. [No total algorithm](research/claims/C012.md) can choose it uniformly. |
| Can a total algorithm return a common reduct whenever its two inputs are convertible? | [No](research/claims/C005.md). Searching for a meeting may run forever on other inputs. |

**What the proofs add.** Statman proved the combinatory results. Our lambda-calculus construction uses Tait and Martin-Löf’s parallel reduction and [Takahashi’s triangle property](formal/FrontierResearch/Triangle.lean) to check finite choices against one target per term. The negative proof adapts Statman’s argument and rules out even a [computable size bound with one input fixed](research/claims/C009.md). See the [source guide](sources/README.md) and [technical appendix](paper/one-step-appendix.tex).

For example, let I be the identity and let Ω reduce to itself. In Ω (I I), contracting Ω once would repeat the same choice forever. A strategy that catches up with every reduct must contract I I first.

## Can both orbits use contractions alone?

[Working paper PDF](output/pdf/contractions.pdf) · [Editable LaTeX](paper/contractions.tex) · [Exact open question](research/questions/Q005.md) · [Lean definition](formal/FrontierResearch/ProtectBeta.lean)

A periodic term returns to itself after one or more rounds of contracting all current redexes in parallel. The terms it visits form one cycle.

**[For each fixed m ≥ 1](research/claims/C032.md), one strategy joins all convertible pairs in every class with at most m cycles.** This includes classes with no periodic terms. Cycle lengths and the number of other reducts are unrestricted. The same program handles all [tagged classes](research/claims/C023.md).

**What remains.** We need one program covering all classes at once, or a proof that none exists. [Theorem 10.1](output/pdf/contractions.pdf#page=14) shows that it would suffice to decide conversion on **closed terms that return after just one complete development**. We can [encode any periodic pair](research/claims/C035.md) this way. We have no [such test](research/claims/C036.md). [Tracking which labels survive](research/claims/C034.md) misses a difference even on two closed examples. [One contraction](research/claims/C037.md) can also change both component classes while preserving the whole conversion class.

The [closed-term strategy formulation](research/claims/C021.md) is equivalent to the full question. The [search bound](research/claims/C031.md) is equivalent to the test above. Neither [the periods alone](research/claims/C032.md) nor [four simple size limits](research/claims/C033.md) settle the search.

## Verify

Run `./formal/check.sh` with Lean 4.33.1 and Python 3. It compiles from clean source, checks the [axiom inventory](formal/audit.json) and replays the proofs in a fresh kernel. To reproduce the PDFs, install [the paper dependencies](paper/README.md#rebuild-or-verify) and run `python3 paper/build.py --check`.

[Proof checks](results/roots.json) · [Paper checks](results/roots-paper.json) · [Article reviews](reviews/journal.md) · [New example review](reviews/roots.md) · [Research state and reviews](STATE.md) · [Claim index](research/INDEX.md) · [Contributing](CONTRIBUTING.md)

AI-assisted research with internal review. No priority or external peer review claim.
