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

**A second route needs no cycle bound.** [Theorem 12.2](output/pdf/contractions.pdf#page=17) would give one strategy for all classes if the following holds. In each class with infinitely many periodic terms, forbid any finite set of terms. Some remaining periodic start must still reach all but finitely many periodic targets. We [verified this for an entire infinite class](research/claims/C039.md).

**[Theorem 30.1](output/pdf/contractions.pdf#page=66) gives a finite test.** Measure distance from a periodic term by the fewest parallel steps. Delete every term at distance at most n. A layer consists of the periodic terms at one distance. Look for an empty layer beyond n+1, or one periodic start at distance n+1 that reaches a whole later layer by ordinary contractions avoiding the deletion.

[Lean verifies each stage of this search](research/claims/C089.md). [Each later target has some start](output/pdf/contractions.pdf#page=67). Must the search succeed for **a single start serving a whole layer**, or an empty layer, at every centre and radius? A proof would solve the contraction-only question. One failed stage is inconclusive.

**[A common return time](research/claims/C094.md) can be computed.** If a term with s syntax nodes returns after a positive number p of rounds, every periodic term convertible to it returns after p·s! rounds. The same argument [reduces a possible failure](research/claims/C095.md) to two sequences computed from one periodic term. These are [ordinary proofs](reviews/layers.md).

**Two shortcuts fail.** The [graph of periodic cycles can be the integer line](research/claims/C093.md). Removing one vertex separates the two tails. In another class [two terms catch every weak head path](research/claims/C092.md) after any permitted detour, even though those paths never repeat. Ordinary contractions still pass the layer test at every radius in both examples.

<details>
<summary>Other tests, examples and limits in Sections 13–29</summary>

**[Theorem 29.1](output/pdf/contractions.pdf#page=64) reduces this condition to pairs on a finite list.** From each forbidden term, list the results of contracting any selection of its redexes in parallel. A periodic term on this list qualifies if it can reach and return from infinitely many periodic terms by ordinary contractions avoiding the deletion. Must any two qualifying terms in the same class have [a surviving periodic predecessor in common](research/claims/C088.md)? Lean verifies [the program that computes the list](research/claims/C087.md). The program leaves eligibility and the pair condition undecided.

**[Theorem 27.1](output/pdf/contractions.pdf#page=58) gives an equivalent test.** Delete any finite set of terms. For each target, collect the surviving periodic terms that can reach it without touching the deletion. If two convertible targets each have infinitely many such predecessors, [must they have one in common](research/claims/C083.md)? The targets can be any terms, including open ones.

**[Section 28](output/pdf/contractions.pdf#page=59) narrows the test to one missing contraction.** Raise a lower bound on term size by removing one exit at a time. It suffices to [check certain paths that used that exit](research/claims/C084.md). An [erasing step can give a detour](research/claims/C085.md), unless it reveals the function needed for the missing contraction. An [example](research/claims/C086.md) shows why a detour may need to start earlier. Even when a redex survives any prescribed number of steps, every choice along that stretch can lead to the same missing contraction. The general test is open.

[Sections 13–15](output/pdf/contractions.pdf#page=20) reduce the test to closed periodic root redexes and prove it for several families. [Section 18](output/pdf/contractions.pdf#page=35) shows that it suffices to check redexes that return in exactly two weak head steps. Weak head reduction contracts at the root when possible and otherwise follows the left side. The period of parallel development remains unrestricted.

[Section 16](output/pdf/contractions.pdf#page=28) handles one direction when a recurrent term’s weak head path never repeats. Every sufficiently late position can reach almost all periodic targets after a finite deletion. [Section 17](output/pdf/contractions.pdf#page=32) gives a sufficient test for the other direction using distance between development orbits.

**[Section 19](output/pdf/contractions.pdf#page=38) shows that this test can fail even when avoidance holds.** In [one nonrepeating class](research/claims/C055.md), infinitely many terms are fixed by parallel development. All such terms visit a common position. [Other contractions](research/claims/C056.md) can avoid it.

**[Section 20](output/pdf/contractions.pdf#page=40) gives a different restriction.** If finite avoidance fails anywhere, it fails in a class with a closed periodic root redex and a [finite trap](research/claims/C061.md). After any path avoiding the trap from a periodic start, weak head steps must hit it. Even a [one-term trap](research/claims/C062.md) can coexist with avoidance.

[Section 21](output/pdf/contractions.pdf#page=43) reduces that condition to [pairs](research/claims/C064.md). Take two terms that each have return paths through infinitely many periodic terms, with the step rules in [the definition](research/claims/C063.md). Can one surviving periodic start reach both? [Section 22](output/pdf/contractions.pdf#page=45) shows that arbitrarily many final steps can be forced as the class varies.

**[Section 23](output/pdf/contractions.pdf#page=46) combines the two approaches.** It would suffice to list periodic terms by computer, with at most one per conversion class. The list must reach every class with infinitely many periodic terms where finite avoidance fails. [Finitely many missed classes](research/claims/C068.md) can be added. We have no such list yet.

**[Sections 24](output/pdf/contractions.pdf#page=48) and [25](output/pdf/contractions.pdf#page=50) narrow the search.** It is enough to list closed periodic terms of the form (λx.b) a, at most one per conversion class. The list must cover every failure containing such a term. A [finite test](research/claims/C074.md) chooses the same substitution throughout each periodic class. This makes the [closed and general list conditions equivalent](research/claims/C073.md).

[Section 26](output/pdf/contractions.pdf#page=53) proves a partial result for the pair test. Suppose two applications have separately convertible left and right parts. For an active target, [one side suffices](research/claims/C076.md). If the starting part on that side is absent from the corresponding positions in the forbidden set, the start can reach the target. [The side can matter](research/claims/C078.md).

[Theorem 26.5](output/pdf/contractions.pdf#page=55) rules out many potential counterexamples to this pair test. A term is recurrent if every reduct can return to it. For two matching active applications to fail the test, one component class must have finitely many recurrent terms. The other must have [two infinite families that cannot reach each other](research/claims/C079.md) after a finite deletion.

[Section 26.2](output/pdf/contractions.pdf#page=56) shows why infinitude alone is too weak. [Two erasing terms](research/claims/C081.md) give such families. Yet every recurrent term in their class hits the deletion within two complete developments. A failure would require [both families to contain whole balls](research/claims/C082.md) of arbitrarily large radius for parallel reduction.

</details>

**What remains.** Prove the [intersection condition](research/questions/Q006.md), construct a [list of representatives](research/claims/C073.md), establish the [comparison criterion](research/claims/C036.md), find another construction, or rule out all strategies. It would suffice to decide conversion on closed terms fixed by one complete development. Neither [surviving labels](research/claims/C034.md) nor [separate comparison of the two parts of an application](research/claims/C037.md) suffice. The [closed-term formulation](research/claims/C021.md) is equivalent to the full question. See [all approaches and limits](research/questions/Q005.md).

## Verify

Run `./formal/check.sh` with Lean 4.33.1 and Python 3. It compiles from clean source, checks the [axiom inventory](formal/audit.json) and replays the proofs in a fresh kernel. To reproduce the PDFs, install [the paper dependencies](paper/README.md#rebuild-or-verify) and run `python3 paper/build.py --check`.

[Latest proof checks](results/layers.json) · [Section 30 proof checks](results/sphere.json) · [Paper checks](results/sphere-paper.json) · [Section 30 review](reviews/sphere.md) · [Article reviews](reviews/journal.md) · [Research state](STATE.md) · [Claim index](research/INDEX.md) · [Contributing](CONTRIBUTING.md)

<details>
<summary>Earlier checks and reviews</summary>

[Proof checks](results/boundary.json) · [Paper checks](results/boundary-paper.json) · [Section 29 review](reviews/boundary.md)

[Proof checks](results/linear.json) · [Paper checks](results/linear-paper.json) · [Section 28.2 review](reviews/linear.md)

[Proof checks](results/separator.json) · [Paper checks](results/separator-paper.json) · [Section 28 review](reviews/separator.md)

[Proof checks](results/sources.json) · [Paper checks](results/sources-paper.json) · [Section 27 review](reviews/sources.md) · [Section 26 proof checks](results/balls.json) · [Paper checks](results/balls-paper.json) · [Section 26 reviews](reviews/sides.md), [recurrence](reviews/components.md) and [parallel balls](reviews/balls.md) · [Section 25 review](reviews/transient.md) · [Section 24 review](reviews/names.md) · [Section 23 review](reviews/anchors.md) · [Sections 21–22 review](reviews/origins.md) · [Section 20 review](reviews/trap.md)

</details>

AI-assisted research with internal review. No priority or external peer review claim.
