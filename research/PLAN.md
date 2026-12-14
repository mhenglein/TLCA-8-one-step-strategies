# Plan

13 December 2026 · Codex TLCA-8 · base 37aa0f9 · exploratory

1. A001 fixes the [quantifiers](problem.md) from the CMU report. Recheck for later proofs before any priority assessment.
2. A002 models one contraction, parallel reduction and marked positions in Lean. Test substitution under binders, self-loops, duplication, nesting and erasure. Require full contextual beta and both directions of the step specification.
3. Q001 tests whether finite tables can be extended with certificates using complete developments. An existential infinite construction may justify termination, but the output must come from finite search on the input.
4. Q002 and Q003 use fresh wrappers to turn finite conversions into paths avoiding a finite table. Test normal endpoints, cycles and when previously separate components merge. For Q002 require actual common reducts. For Q003 prove coverage from a single seed.
5. Q004 tests a growing reduct family against a total proposed selector. Prove a lower bound for every reduction order, including computations inside arguments before the head fires.

For each route, stop and record a counterexample if an invariant fails. A proof must cover all terms, include a computability argument and survive independent source and proof review. Check exact theorem dependencies, replay from clean source and link each theorem in the paper. Publish no conclusion from finite tests alone.

## Outcome

C002 implements the certificate search. C004 implements the chain extension. For C003 the final proof uses [A004](approaches/A004.md) to redirect that enumeration at certified centers. C005 uses a single program covering every input pair. [Exact declarations](../formal/FrontierResearch.lean) and [the first clean replay](../results/all.json) cover the four targets. The earlier cycle construction is historical. Any future work on reduction-only meetings must state a separate problem.

## Follow-up checks at 6258048

1. Test the closed-domain reading with an erasing expansion. [C007](claims/C007.md) proves the failure of unrestricted E and C to preserve closedness and supplies the restricted maps. Recheck [C002](claims/C002.md), [C003](claims/C003.md) and [C004](claims/C004.md) against both domains.
2. Use the projection argument in both directions and concatenate pairwise meetings. [C006](claims/C006.md) verifies the one-target condition and simultaneous finite meetings.
3. Strengthen [C005](claims/C005.md) to defeat even numerical bounds with B fixed. [C008](claims/C008.md) proves the representation direction for all defined recursive runs. [C009](claims/C009.md) removes any reliance on the earlier template input by proving the result directly on bijective arithmetic codes.
4. Check the [combined proof](../results/strengthened.json), [reader objections](../reviews/strengthening.md) and [paper](../paper/README.md). The [original question](problem.md) is unchanged.

## Further checks and extensions

Start at d4411f7. [Uniform effectiveness](claims/C010.md) establishes the numerical claim for the five executable witnesses. Then replace padded ranks and redundant successor searches. Use the fixed-right diagonal to study the cost of meetings and whether seeds can be found uniformly. Harden the checks, revise the paper, separate the abstract graph arguments and test the contraction-only variant on its own. Keep [the four source statements](problem.md) fixed.

[The lookup uses the self-request](claims/C010.md). The two follow-up questions have negative answers, with [a nonvacuous meeting](claims/C011.md) and [a finite example with two seeds](claims/C012.md). The standalone verifier checks an independently expanded theorem type. See [issue 20](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/20).

The [revised paper](../output/pdf/one-step.pdf) and [appendix](appendix.md) cover the four original questions. The [abstract results](claims/C013.md) separate the hypotheses behind the three algorithms. The [contraction-only investigation](approaches/A005.md) rules out one shortcut and proves a conditional theorem. The [separate question](questions/Q005.md) concerns how to avoid incompatible commitments. It is separate from all four original results.

## Contraction-only result · 14 December 2026

[Q006](questions/Q006.md) and [Q005](questions/Q005.md) have positive answers. [A044](approaches/A044.md), [A047](approaches/A047.md) and [A048](approaches/A048.md) give the route via integer labels and two colours. [A049](approaches/A049.md) proves the result directly with finite grids. See [C098](claims/C098.md) for the mathematical argument, [C099](claims/C099.md) for the effective construction and [the review](../reviews/layers-proof.md) for the checked scope. A distinct next question is [comparison on closed fixed points](claims/C036.md). The paper and earlier plans below predate this conclusion.

## Contraction-only investigation

[Q005](questions/Q005.md) has its own target. Starting from 174acb1, [A006](approaches/A006.md) isolates recurrent components, protects witnessed comparisons between keys and tests whether one computable radius could protect all of them. [C018](claims/C018.md) rules that out. [A007](approaches/A007.md) tests whether the remaining problem can be solved from the graph hypotheses alone. [C019](claims/C019.md) gives a counterexample on natural numbers. See [the note](../paper/contractions.md) for the proofs and [the replay](../results/recurrence.json) for the combined sources.

[A008](approaches/A008.md) reduces Q005 exactly to finding [one cofinal strategy that joins recurrent forks](claims/C020.md). This leaves a question about ordinary beta steps in recurrent components.

[A009](approaches/A009.md) removes open inputs from the required behavior and stationary steps from the fork test. [C021](claims/C021.md) gives the new equivalence. [C022](claims/C022.md) improves the guarantee and checks that delayed comparisons still obstruct this approach.

[A010](approaches/A010.md) uses an independent counter already inside the class. [C023](claims/C023.md) proves coverage and [C024](claims/C024.md) verifies that it goes beyond every computable comparison bound. Recurrent applications lack this particular counter.

Next isolate a property of actual beta steps that keeps later connections available after a finite commitment, or build a beta term forcing two permanent, incompatible choices. Conversion steps and bounded comparison tests do not suffice. The original four targets remain unchanged.

## Paper publication and future updates

[Issue 36](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/36) covers both the original paper and the separate contraction-only working paper. For this and subsequent updates keep editable LaTeX with all required local files, matching PDFs, direct README links and a reproducible build on the public default branch. Inspect a clean build and verify the published files and links. Keep partial results explicit.

## Complete developments

[A011](approaches/A011.md) proves access to all sufficiently late developments on nonrepeating classes under a stronger certificate. [C025](claims/C025.md) gives a uniform strategy and [C026](claims/C026.md) combines it with the counter. [A012](approaches/A012.md) keeps a consecutive block of phases reachable. [C027](claims/C027.md) proves a sufficient condition for Q005. [C028](claims/C028.md) applies it and [C029](claims/C029.md) shows both the gain and the limits of finite certification.

[A013](approaches/A013.md) projects a path onto periodic points ([C030](claims/C030.md)). A total computable bound on the distance to the target cycle with two supplied return times is equivalent to negative periodic comparison ([C031](claims/C031.md)). [C032](claims/C032.md) gives one strategy for each fixed cycle count and rules out using only the periods.

[A014](approaches/A014.md) tests paths bounded by the larger endpoint score. [C033](claims/C033.md) gives explicit counterexamples for minimum, maximum, sum and mean syntax sizes on a cycle. This leaves the general criterion of C031 open.

[A015](approaches/A015.md) tests survival of constructor labels. [C034](claims/C034.md) gives a finite test for each palette and an example defeating all such tests. [A016](approaches/A016.md) rotates all phases into a single fixed point. [C035](claims/C035.md) proves fidelity and [C036](claims/C036.md) gives the equivalent comparison criterion on closed fixed points.

[A017](approaches/A017.md) tested componentwise comparison. [C037](claims/C037.md) refutes both implications in a single closed example. [A018](approaches/A018.md) gives a construction using finite balls and meetings for skipped terms. [C038](claims/C038.md) proves its conditional correctness and [C039](claims/C039.md) verifies [Q006](questions/Q006.md) on the full identity-chain class. The general condition remains open.

[A019](approaches/A019.md) proves [C040](claims/C040.md) by removing unchanged constructors and closing free variables using inert markers. This reduces Q006 to classes with a closed periodic root redex. See [issues 57](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/57), [58](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/58) and [review 59](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/59). The test of finite internal families began in [issue 60](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/60). This is a separate hypothesis, already false for an argument carrying the identity chain. Keep the implication separate from a general answer to Q005.

[A020](approaches/A020.md) separates internal steps from the weak head path. [C041](claims/C041.md) narrows possible failures and [C042](claims/C042.md) checks the transfer of late paths. See [issue 61](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/61) and [review 62](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/62).

[A021](approaches/A021.md) proves [C043](claims/C043.md), ruling out the second alternative of C041 by lifting across the phases of each cycle. See [issue 63](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/63) and [review 64](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/64). The case with infinite internal families remains open. [Issue 65](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/65) tests return to periodic targets outside a finite forbidden set.

[A022](approaches/A022.md) settles the family L a in [C044](claims/C044.md). [A023](approaches/A023.md) proves a return path and gives the [remaining test for (E)](claims/C045.md). See [issue 66](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/66) and [review 67](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/67). This raised [the question of infinitely many nonrepeating paths from periodic terms through a fixed term](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/68). See A026 for repeating paths and A027 for the answer to this question.

[A024](approaches/A024.md) in [issue 69](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/69) removes the incidence assumption for the direction from late positions. [C046](claims/C046.md) and [C047](claims/C047.md) have separate [review and verification](../reviews/context.md) under [issue 70](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/70). Test the reverse direction by tracing a whole development cycle before its first forbidden visits. Any remaining failure must also have a finite prefix at each starting term covering all periodic targets by internal suffixes. Keep repeating paths separate.

[A025](approaches/A025.md) in [issue 72](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/72) gives the [bounded distance criterion](claims/C048.md) and [projection lemma](claims/C049.md). See [the application counterexample](claims/C050.md), [the new infinite class](claims/C051.md) and [review 73](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/73). The proposed converse for [issue 71](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/71) fails by [C057](claims/C057.md).

[A026](approaches/A026.md) gives [independence](claims/C052.md), [descent](claims/C053.md) and the [two-step restriction](claims/C054.md) in [issues 74](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/74), [75](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/75) and [76](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/76). A short repeating path can still carry the entire avoidance problem. [A028](approaches/A028.md) now handles a finite marked test in a least failure.

[A027](approaches/A027.md) answers [issue 68](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/68) in [issues 77](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/77) and [78](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/78). See [the fixed predecessors](claims/C055.md), [the detour](claims/C056.md) and [the counterexample to necessity of C048](claims/C057.md). Continue [issue 71](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/71) with no bound on orbit distance. Seek access to one clear position by growing an inner term before the outer argument is consumed. Check that the route preserves a large term at every step, including before the inner term grows. Keep unconditional Q005 separate.

[A028](approaches/A028.md) answers [issue 79](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/79) under a precise root hypothesis. See [the extraction](claims/C058.md) and [exposure at a least failure](claims/C059.md). [A029](approaches/A029.md) answers [issue 80](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/80) by [uniform access](claims/C060.md), [reduction to a finite trap](claims/C061.md) and [a counterexample to the converse](claims/C062.md). [Issue 81](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/81) records the [independent reviews](../reviews/trap.md).

[A030](approaches/A030.md) answers [issue 83](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/83) with a [finite list](claims/C063.md) and the [pair criterion](claims/C064.md). The list can omit [infinitely many active origins](claims/C065.md). [A031](approaches/A031.md) answers [issue 82](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/82) with [arbitrarily long forced suffixes](claims/C066.md), even in classes satisfying avoidance. [Issue 84](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/84) covers [review](../reviews/origins.md), verification and integration.

Next, test whether two active origins in a trapped class can have disjoint sets of periodic predecessors after a finite deletion. Try to transport a path to the second origin through a long internal expansion at the first. Keep an actual path avoiding the deletion, including its endpoints. A failure of the pair criterion would refute Q006 and leave Q005 open.

[A032](approaches/A032.md) combines both routes in [issue 86](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/86). See [the partial transversal criterion](claims/C067.md), [finite additions](claims/C068.md), [self-loop controls](claims/C069.md) and [review](../reviews/anchors.md). Test whether a list can be confined to [periodic root redexes](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/87). Handle binders, stable products and the possibility that a name picked for a finite class collides with an earlier name. Keep the [nonrepeating detour](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/85) separate.

[A033](approaches/A033.md) resolves the root restriction in [C070](claims/C070.md) using [finite certificates](claims/C071.md) and [two controls](claims/C072.md). See [review](../reviews/names.md). [Issue 89](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/89) asks whether one can choose a closing substitution uniformly on a class. Test whether a fresh variable placed at copies of a closed inert term can persist through complete developments. A marker whose copies all disappear may allow recovery despite accidental occurrences. This would narrow the list problem. It would not supply the list.

[A034](approaches/A034.md) proves the [closed restriction](claims/C073.md) with an [exact erasure test](claims/C074.md). The [examples](claims/C075.md) cover regeneration, persistence and closing an open fixed point. See [review](../reviews/transient.md). The list is still missing. Return to [the pair test](questions/Q006.md). A proof that a periodic start can always reach both active origins under the stated conditions would make the empty list sufficient. A failure would still leave the selection route open. [Issue 93](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/93) tests whether two large children of one reachable application allow the paths to an origin with separately convertible children.

[A035](approaches/A035.md) answers [issue 93](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/93). [One side works](claims/C076.md) uniformly over all applications with matching components. If two matching active origins are separated, [the same component](claims/C077.md) must stay confined whenever a reachable application matches. [The forced example](claims/C078.md) rules out always using the left. See the [review](../reviews/sides.md). Next, test whether a confined component can enforce separation, including when it is normal. For distinct component classes, [C037](claims/C037.md) precludes inferring a match from a root contraction. [Issue 95](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/95) asks whether separation of matching terms forces two infinite families of recurrent components that cannot reach one another outside a finite set.

[A036](approaches/A036.md) proves [the obstruction](claims/C079.md) in [issue 95](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/95). Apply the construction twice before using confinement to force recurrence in both projections. [The two-layer control](claims/C080.md) then gives the pair test for that origin against all matching active applications. See [review](../reviews/components.md). [Issue 97](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/97) asks whether these two infinite sets can occur.

[A037](approaches/A037.md) gives [an example](claims/C081.md) and proves [a stronger necessary condition](claims/C082.md) in [issue 98](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/98). See the [review](../reviews/balls.md). Next test whether a fixed finite deletion can separate two such sets that both contain arbitrarily large balls of parallel reducts. A centre may depend on the radius. Also consider changes of component classes at the root.

[A038](approaches/A038.md) removes component comparisons from the statement of the [global test](claims/C083.md) in [issue 100](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/100). Test whether two disjoint infinite sets of periodic predecessors can arise for arbitrary convertible targets after a common finite deletion. Any witness needs both an unbounded supply of distinct periodic terms on each side and exclusion of every common periodic start. A finite search cannot establish either condition. See [review](../reviews/sources.md).

[A039](approaches/A039.md) gives a [directed test](claims/C084.md) and [an erasure detour](claims/C085.md). See the [review](../reviews/separator.md). [A040](approaches/A040.md) tested moving the missing contraction earlier through steps that use their argument exactly once.

[Issue 105](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/105) found a [counterexample to this repair](claims/C086.md) where the redex already exists. See the [independent readings](../reviews/linear.md). Next consider the restricted directed test when neither large target reaches the other. Study the first point on the approach to the deletion from which a return to the starting target is impossible. A disproof of [Q006](questions/Q006.md) would still leave [Q005](questions/Q005.md) open.

## One parallel round from a finite deletion

[A041](approaches/A041.md) tested a two-round list in [issue 107](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/107). Reversing a crossing gives a [one-round cover](claims/C087.md). [C088](claims/C088.md) makes the pair test equivalent to (E) in each class with infinitely many periodic terms. See [the two readings](../reviews/boundary.md).

The next question is whether two eligible members of this finite list can have disjoint sets of surviving periodic predecessors. Both have infinite mutual return sets. If either reaches the other, it is a common predecessor. Focus on the case with no path in either direction. Listing the parallel outcomes does not decide which ones qualify. Keep this test separate from selecting one program for [Q005](questions/Q005.md).

## Finite certificates on two layers

[A042](approaches/A042.md) replaces eligibility by a finite search in [issue 109](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/109). [C089](claims/C089.md) proves the equivalence and gives a total checker for one stage. See [the readings](../reviews/sphere.md).

Every periodic target beyond the first surviving layer can be reached from some periodic start on that layer. Can beta reduction supply a single start for all periodic targets of some later layer? Determine whether this holds at every radius and every periodic centre. A uniform bound on the search is unnecessary. A finite failed stage leaves the search open.

## Shortest paths in the cycle graph

[Issue 111](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/111) asks whether a common source can fail for two infinite paths. [A043](approaches/A043.md) and [C090](claims/C090.md) reduce failure to a doubly infinite shortest path with separated tails in a single class. The [ordinary argument](../reviews/lines.md) uses the classwise criterion of C088. The absence of such separated lines in beta reduction remains open. [C091](claims/C091.md) rules out a shortcut. The two boundary rays in a class generated by two chains of identities form a shortest line. A route through the interior still bypasses every deletion. Test whether every such line allows [infinitely many midpoints](approaches/A043.md#a-test-using-midpoints) of shortest paths between opposite positions. Finiteness alone would leave longer detours untested.

## Article and working paper editions

[Issue 46](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/46) applies the [permanent publication rules](../AGENTS.md#publication-standard) after the investigation in [issue 45](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/45) reached a safe checkpoint. Keep editable LaTeX, the bibliography and style, the matching PDFs at both stable paths and the downloadable source package together on main for every revision. Check the [main paper](../paper/one-step.tex) and [working paper](../paper/contractions.tex) including their appendices against the previous edition, declarations and original statements. Require independent readings, clean source and package builds, visual inspection of every page, repository checks and public readback. Keep conditional results distinct from an answer to [Q005](questions/Q005.md).
