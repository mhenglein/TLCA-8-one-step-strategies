# Source notes and bibliography

First checked here on 13 December 2026. Dates below distinguish the original works from online copies. No priority claim.

* Richard Statman, [TLCA 8](https://tlca.di.unito.it/opltlca/problem8.pdf), 1993, sheet updated 4 February 2014, p. 1. [Anthology](https://tlca.di.unito.it/opltlca/opltlcase2.html), July 2014. Four transfers, with a warning about disjoint residuals. The sheet omits the word “conversion” in item 2. It does not specify a closed-term restriction.
* Rick Statman, [Effective Reduction and Conversion Strategies for Combinators](https://kilthub.cmu.edu/articles/journal_contribution/Effective_reduction_and_conversion_strategies_for_combinators/6477296), CMU report 96-195, October 1996. [Full scan](https://ndownloader.figshare.com/files/11909192), printed page numbers below, add two for PDF pages. Read through §6, checked symbols on pp. 5, 6 and 8 against page images.
  * §1 p. 1 works with weak S,K reduction. Effectivity explicitly requires total recursiveness after coding. This controls over other uses of “effective”.
  * §2 pp. 2-5, algorithm A and proposition. The normal case is fixed. Priorities track sets of residuals along bounded paths. The choice at step 3 relies on disjointness to protect depth.
  * §3 pp. 5-6. The function takes two terms without a conversion proof. Correctness is conditional on convertibility. The author dates the negative argument to 1987. His second result concerns a separate strategy updating a pair. The proof uses a delayed numeral and a growing family of reducts.
  * §4 pp. 6-8. One unary successor, one existential seed per class. The proof uses injectivity and a least representative. Infinite forward coverage from every member would force a finite cycle by returning to the starting point.
  * §5 pp. 8-11. Check both reduction arrows in (2) on p. 8. Intersection of two conversion orbits alone is insufficient. The section explicitly sets aside reduction-only CR. Our target is the displayed definition, independent of the proof of algorithm C.
* Statman, [RTA 1997, LNCS 1232, pp. 299-307](https://doi.org/10.1007/3-540-62950-5_79). Springer abstract items 1-4 match the report's §2-5 and specify one screenful of memory. Only the abstract, references and metadata were available there. A line-by-line comparison of the proceedings text remains open.
* H. Barendregt, [The Lambda Calculus, revised edition](https://pages.jh.edu/rrynasi1/FoundationsOFMath/Literature/LambdaCalculus/Barendregt1984TheLambdaCalculus.ItsSyntax%2BSemantics.RevisedEdition.pdf#page=173), 1984, §§13.1-3, exercise 13.6.6. Distinguishes recursive from a less precise efficiency requirement. The recursive CR construction permits several reductions per call.
* J. A. Bergstra and J. W. Klop, Church-Rosser strategies in the lambda calculus, TCS 9 (1979), 27-38. Many-step result as reported by the following source, not independently rederived from the original article.
* J. W. Klop, V. van Oostrom and F. van Raamsdonk, [Reduction Strategies and Acyclicity](https://doi.org/10.1007/978-3-540-73147-4_5), 2007, [author copy](https://www.cs.vu.nl/~femke/ps/jpj60.pdf#page=16), Definition 6, §§6-7, Theorems 8-11. Many-step CR on effective CR systems, one-step cofinality for CL, higher-order obstruction and the open reduction-only CR question at the time. Their reference 14 pagination conflicts with Springer. Use Springer.

## Search limits

The [OpenAlex record](https://openalex.org/W1500208768) had two indexed citations, one relevant (the 2007 survey). Title, TLCA, cofinality, enumeration and one-step searches on the web and GitHub README searches including Statman and TLCA did not locate a verified full solution. The [OpenTCS entry](https://www.opentcs.cc/problems/one-step-strategies-in-lambda-calculus/) repeats the older list. Indexing is incomplete.

## SHA-256 of consulted files

| Local label | SHA-256 |
|---|---|
| TLCA sheet | `0ba32e3b5a0de52e64b0152a5a213beddafa00b3f8efa133e9f5fa21e425fb5c` |
| CMU full scan | `0b187746a6a076385e80fd4e4c8cbd4697142872fb540eaa50af80cff953c1c5` |
| KOVR author copy | `37a1153e9281580a16e9d479348b2f98e3636788d5c3faf663547bf2c3974770` |

## Background for the proofs

* The proof of [C002](../research/claims/C002.md) uses Tait and Martin-Löf parallel reduction with Takahashi's triangle property. See [Setzer, §2.1, Theorem 2.1.15 and proof](https://csetzer.github.io/articles/constrmath.pdf#page=34) for beta confluence and [Kaiser, §2.4](https://www.ps.uni-saarland.de/static/kaiser-diss/files/thesis-publication.pdf#page=34) for the triangle formulation. This concerns full beta, with no normalization assumption.
* For [C005](../research/claims/C005.md), see [the recursive functions appendix](https://plato.stanford.edu/archives/sum2024/entries/lambda-calculus/recursive-functions.html) on Church's representation theorem. Closed terms can compute every total recursive unary numerical function on Church numerals. Equality with the numeral suffices, since confluence and normality give a reduction to it.

* [Recursive Functions, Stanford Encyclopedia of Philosophy](https://plato.stanford.edu/entries/recursive-functions/), §§2.1 and 2.2.1, Definition 2.5 and the preceding minimization rule. Checked 13 December 2026. Composition, primitive recursion and unbounded minimization generate the partial recursive functions. A recursive function in the sense used here is total. Every test preceding the least zero must terminate. [RecursiveCode](../formal/FrontierResearch/RecursiveCode.lean) puts the counter first and checks that rule in both directions. See [C008](../research/claims/C008.md) for the proof of the representation direction and [C009](../research/claims/C009.md) for the arithmetic tree codes. Neither uses a representation axiom.

## Release search on 13 December 2026

Repeated searches for the problem number, title and combinations of Statman, one-step, cofinality, lambda calculus, arXiv and Lean. Checked GitHub README matches, including available TLCA collections, and the [indexed citations to the 2007 survey](https://api.openalex.org/works?filter=cites:W1777396002). The retrieved titles did not identify a settlement of the four clauses. Rechecked the [RTA table of contents](https://link.springer.com/book/10.1007/3-540-62950-5?page=2). The report remains the full source for the definitions here. Search results, metadata and publication dates cannot rule out earlier proofs or an unpublished solution.

## Contraction-only question

Checked 13 December 2026 for [Q005](../research/questions/Q005.md). These references concern different hypotheses.

* Klop, van Oostrom and van Raamsdonk, [§6, Definition 6, Theorems 8–10 and Figure 6](https://www.cs.vu.nl/~femke/ps/jpj60.pdf#page=16), 2007. A functional CR strategy has intersecting orbits and is cofinal. A computable strategy taking several steps per call can jump past intermediate choices. The question in §6 asks for one contraction per call. [Statman §5, p. 8](https://ndownloader.figshare.com/files/11909192#page=10) distinguishes this from the conversion strategy in the original item 2.
* Ievgen Ivanov, [Generalization of Church-Rosser Strategies for Confluent Abstract Rewriting Systems of the Smallest Uncountable Cardinality](https://wrla2026.github.io/preproceedings/preproceedings.pdf#page=10), WRLA 2026 preproceedings. Definitions 1–3 on printed p. 4 describe the deterministic strategy as a subrelation with the same normal forms. [Proposition 2(1), p. 6](https://wrla2026.github.io/preproceedings/preproceedings.pdf#page=12) gives existence on countable confluent systems. Its proof chooses a directed graph in each component without requiring a recursive choice. This does not contradict [C019](../research/claims/C019.md). Reviewed the preproceedings PDF, SHA-256 `0a1b7bb9c1df373c76f57918c6fc02b5e82f0230e16d545ecea9c85f05210922`. The cited Isabelle development was not replayed here.
* Shoji Sekimoto and Sachio Hirokawa, [One-step recurrent terms in λ-β-calculus](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0591-13.pdf#page=4), RIMS Kôkyûroku 591 (1986), pp. 121–137. Theorem 1.2 on p. 124 separates return from every immediate successor from return from every descendant. [Lemma 1.4, p. 126](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0591-13.pdf#page=6) states the full development criterion used in [C016](../research/claims/C016.md). It credits the equivalence to reference 3, Böhm and Micali. SHA-256 of the Kyoto PDF is `bac180a2c4d1df7d0456785f18065226d4882293b5cd6db4a5cc5d0f98f9d98d`.
* Corrado Böhm and Silvio Micali, [Minimal forms in λ-calculus computations](https://doi.org/10.2307/2273363), Journal of Symbolic Logic 45 (1980), pp. 165–171. The journal abstract describes semideciding possession of a minimal form via the Knuth–Gross strategy. The specific attribution of the criterion above comes from Sekimoto and Hirokawa. We did not inspect the full 1980 text. [DirectedReturn.recurrent_iff](../formal/FrontierResearch/DirectedReturn.lean) proves the criterion directly from development projection.
