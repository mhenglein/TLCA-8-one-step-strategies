# TLCA 8 · Effective one-step strategies

**Do Statman’s four results for combinatory logic hold in untyped lambda calculus?** Yes, under the step rules in [Statman’s 1996 report](sources/README.md). Lean checks all four answers. **Joining by contractions alone also holds**, with normal forms fixed. See the [strategy](research/claims/C099.md) and its [Lean theorem](formal/FrontierResearch/LayersResult.lean).

[Four answers to TLCA 8 (PDF)](output/pdf/one-step.pdf) · [Joining by contractions alone (PDF)](output/pdf/contractions.pdf) · [Editable LaTeX](paper/one-step.tex) · [All LaTeX sources (ZIP)](https://raw.githubusercontent.com/mhenglein/TLCA-8-one-step-strategies/main/output/latex/TLCA-8-sources.zip) · [Lean proof](formal/FrontierResearch.lean) · [Original question](https://tlca.di.unito.it/opltlca/problem8.pdf)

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

**Yes.** [One computable function](research/claims/C099.md) fixes normal forms and otherwise contracts one redex. Starting from any two β-convertible terms, open or closed, its two orbits meet. Each call rebuilds a finite table from the current term. The program never needs to decide conversion.

[Proof of finite avoidance](research/claims/C098.md) · [Algorithm](research/claims/C099.md) · [Lean statement](formal/FrontierResearch/LayersResult.lean) · [Independent readings](reviews/layers-proof.md) · [Clean verification](results/layers-joining.json)

A term is periodic if it returns to itself after one or more rounds of developing all current redexes in parallel. **After any finite deletion**, in a class with infinitely many periodic terms, one surviving periodic start still reaches all but finitely many periodic targets. The paths use ordinary contractions and may pass through nonperiodic terms.

The key idea is to place two paths on the sides of a square. A finite obstruction would force each middle row to visit a small term close to the diagonal. Far enough apart, the rows would have different patterns of small terms. The [grid proof](research/claims/C098.md) bounds the number of patterns independently of the length of the paths.

This proves that the [finite search](formal/FrontierResearch/LayersSearch.lean) succeeds at every periodic centre and radius. Delete the ball of parallel radius n. A later periodic layer beyond distance n+1 is empty, or **one** periodic start at distance n+1 can reach a whole such layer while avoiding the ball. The [certificate program](formal/FrontierResearch/LayersCertificate.lean) even computes one start serving all sufficiently distant periodic targets, or detects that the ball already contains them all. Finite avoidance supplies the missing premise of the [earlier construction](research/claims/C038.md).

**Reading the [contraction paper](output/pdf/contractions.pdf).** Theorem 1.2 states [the general result](research/questions/Q005.md). Start at [Section 31](output/pdf/contractions.pdf#page=67) for [finite avoidance](research/questions/Q006.md) or [Section 35](output/pdf/contractions.pdf#page=75) for the two programs. The [finite table construction](output/pdf/contractions.pdf#page=17) explains why the strategy can keep every earlier choice. [Main LaTeX](paper/contractions.tex) · [Grid proof and programs](paper/contractions-grid.tex) · [Examples](paper/contractions-examples.tex) · [Lean declaration map](output/pdf/contractions.pdf#page=84)

**Two shortcuts fail.** The [graph of periodic cycles can be the integer line](research/claims/C093.md). Removing one vertex separates the two tails. In another class [two terms catch every weak head path](research/claims/C092.md) after any permitted detour, even though those paths never repeat. Ordinary contractions still pass the layer test at every radius in both examples.

<details>
<summary>Earlier routes, examples and limits</summary>

[One common return time](research/claims/C094.md) for a class can be computed from a witnessed return. The [alternative argument](research/claims/C097.md) uses this classification. These are ordinary proofs. The Lean proof uses only two finite paths at a time.

[Section 8](research/claims/C032.md) first gave a strategy for each fixed bound on the number of cycles. [Theorem 12.2](output/pdf/contractions.pdf#page=17) removed this bound assuming finite avoidance. [Theorem 30.1](output/pdf/contractions.pdf#page=66) equated avoidance with [eventual success](research/claims/C089.md) of a finite stage test. The following equivalent conditions now hold.

**[Theorem 29.1](output/pdf/contractions.pdf#page=64) reduces this condition to pairs on a finite list.** From each forbidden term, list the results of contracting any selection of its redexes in parallel. A periodic term on this list qualifies if it can reach and return from infinitely many periodic terms by ordinary contractions avoiding the deletion. Any two qualifying terms in the same class have [a surviving periodic predecessor in common](research/claims/C088.md). Lean verifies [the program that computes the list](research/claims/C087.md). The program lists candidates without deciding eligibility.

**[Theorem 27.1](output/pdf/contractions.pdf#page=58) gives an equivalent test.** Delete any finite set of terms. For each target, collect the surviving periodic terms that can reach it without touching the deletion. If two convertible targets each have infinitely many such predecessors, [their intersection is infinite](research/claims/C083.md). The targets can be any terms, including open ones.

**[Section 28](output/pdf/contractions.pdf#page=59) narrows the test to one missing contraction.** Raise a lower bound on term size by removing one exit at a time. It suffices to [check certain paths that used that exit](research/claims/C084.md). An [erasing step can give a detour](research/claims/C085.md), unless it reveals the function needed for the missing contraction. An [example](research/claims/C086.md) shows why a detour may need to start earlier. Even when a redex survives any prescribed number of steps, every choice along that stretch can lead to the same missing contraction. The general test now follows from finite avoidance.

[Sections 13–15](output/pdf/contractions.pdf#page=20) reduce the test to closed periodic root redexes and prove it for several families. [Section 18](output/pdf/contractions.pdf#page=35) shows that it suffices to check redexes that return in exactly two weak head steps. Weak head reduction contracts at the root when possible and otherwise follows the left side. The period of parallel development remains unrestricted.

[Section 16](output/pdf/contractions.pdf#page=29) handles one direction when a recurrent term’s weak head path never repeats. Every sufficiently late position can reach almost all periodic targets after a finite deletion. [Section 17](output/pdf/contractions.pdf#page=32) gives a sufficient test for the other direction using distance between development orbits.

**[Section 19](output/pdf/contractions.pdf#page=38) shows that this test can fail even when avoidance holds.** In [one nonrepeating class](research/claims/C055.md), infinitely many terms are fixed by parallel development. All such terms visit a common position. [Other contractions](research/claims/C056.md) can avoid it.

**[Section 20](output/pdf/contractions.pdf#page=40) gives a different restriction.** If finite avoidance fails anywhere, it fails in a class with a closed periodic root redex and a [finite trap](research/claims/C061.md). After any path avoiding the trap from a periodic start, weak head steps must hit it. Even a [one-term trap](research/claims/C062.md) can coexist with avoidance.

[Section 21](output/pdf/contractions.pdf#page=44) reduces that condition to [pairs](research/claims/C064.md). Take two terms that each have return paths through infinitely many periodic terms, with the step rules in [the definition](research/claims/C063.md). One surviving periodic start can reach both. [Section 22](output/pdf/contractions.pdf#page=45) shows that arbitrarily many final steps can be forced as the class varies.

**[Section 23](output/pdf/contractions.pdf#page=47) combines the two approaches.** It would suffice to list periodic terms by computer, with at most one per conversion class. The list must reach every class with infinitely many periodic terms where finite avoidance fails. [Finitely many missed classes](research/claims/C068.md) can be added. Since there are no failures, the empty list suffices.

**[Sections 24](output/pdf/contractions.pdf#page=48) and [25](output/pdf/contractions.pdf#page=51) narrow the search.** It is enough to list closed periodic terms of the form (λx.b) a, at most one per conversion class. The list must cover every failure containing such a term. A [finite test](research/claims/C074.md) chooses the same substitution throughout each periodic class. This makes the [closed and general list conditions equivalent](research/claims/C073.md).

[Section 26](output/pdf/contractions.pdf#page=53) proves a partial result for the pair test. Suppose two applications have separately convertible left and right parts. For an active target, [one side suffices](research/claims/C076.md). If the starting part on that side is absent from the corresponding positions in the forbidden set, the start can reach the target. [The side can matter](research/claims/C078.md).

[Theorem 26.5](output/pdf/contractions.pdf#page=55) rules out many potential counterexamples to this pair test. A term is recurrent if every reduct can return to it. For two matching active applications to fail the test, one component class must have finitely many recurrent terms. The other must have [two infinite families that cannot reach each other](research/claims/C079.md) after a finite deletion.

[Section 26.2](output/pdf/contractions.pdf#page=56) shows why infinitude alone is too weak. [Two erasing terms](research/claims/C081.md) give such families. Yet every recurrent term in their class hits the deletion within two complete developments. A failure would require [both families to contain whole balls](research/claims/C082.md) of arbitrarily large radius for parallel reduction.

</details>

**A separate open question.** Can a total algorithm decide β-conversion on [closed terms fixed by one complete development](research/claims/C036.md)? The joining proof needs only positive evidence. [Comparing the two parts of an application separately](research/claims/C037.md) can fail even for a single contraction.

## Verify

Run `./formal/check.sh` with Lean 4.33.1 and Python 3. It compiles from clean source, checks the [axiom inventory](formal/audit.json) and replays the proofs in a fresh kernel. To reproduce the PDFs, install [the paper dependencies](paper/README.md#rebuild-or-verify) and run `python3 paper/build.py --check`.

[Latest proof checks](results/layers-joining.json) · [Paper checks](results/layers-paper.json) · [Paper review](reviews/layers-paper.md) · [Line and trap checks](results/layers.json) · [Section 30 proof checks](results/sphere.json) · [Section 30 paper checks](results/sphere-paper.json) · [Section 30 review](reviews/sphere.md) · [Article reviews](reviews/journal.md) · [Research state](STATE.md) · [Claim index](research/INDEX.md) · [Contributing](CONTRIBUTING.md)

<details>
<summary>Earlier checks and reviews</summary>

[Proof checks](results/boundary.json) · [Paper checks](results/boundary-paper.json) · [Section 29 review](reviews/boundary.md)

[Proof checks](results/linear.json) · [Paper checks](results/linear-paper.json) · [Section 28.2 review](reviews/linear.md)

[Proof checks](results/separator.json) · [Paper checks](results/separator-paper.json) · [Section 28 review](reviews/separator.md)

[Proof checks](results/sources.json) · [Paper checks](results/sources-paper.json) · [Section 27 review](reviews/sources.md) · [Section 26 proof checks](results/balls.json) · [Paper checks](results/balls-paper.json) · [Section 26 reviews](reviews/sides.md), [recurrence](reviews/components.md) and [parallel balls](reviews/balls.md) · [Section 25 review](reviews/transient.md) · [Section 24 review](reviews/names.md) · [Section 23 review](reviews/anchors.md) · [Sections 21–22 review](reviews/origins.md) · [Section 20 review](reviews/trap.md)

</details>

AI-assisted research with internal review. No priority or external peer review claim.
