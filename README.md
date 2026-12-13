# TLCA 8 · Effective one-step strategies

**Original results** · [Four-page PDF](output/pdf/one-step.pdf) · [LaTeX](paper/one-step.tex) · [Technical appendix](research/appendix.md) · [Combined Lean theorem](formal/FrontierResearch.lean) · [Original question](https://tlca.di.unito.it/opltlca/problem8.pdf) · [Source guide](sources/README.md)

**Contraction-only question** · [Working paper PDF](output/pdf/contractions.pdf) · [LaTeX](paper/contractions.tex) · [Shared style](paper/tlca8.sty) · [Build both papers](paper/README.md#rebuild-or-verify)

**All four results transfer under Statman’s definitions.** The first three give algorithms. The fourth proves that no algorithm can always return a common reduct on convertible inputs and still halt on every pair. Lean checks one total recursive program for each positive result. The [clean verification](results/rays.json) passed 354 exact axiom checks and fresh kernel replay.

Take M = Ω (I I), where Ω reduces to itself and I is the identity. Contracting Ω leaves M unchanged. A function that sees only M will make that same choice forever. To catch up with the alternative reduction to Ω I, it must contract I I instead.

[Our selector](formal/FrontierResearch/Cofinal.lean) builds finite tables of choices. Before adding a step it checks that every assigned term still has a route to a reduct of its complete development. This single target is [equivalent to cofinality](research/claims/C006.md). The search terminates but can be very expensive.

| Statement from Statman | Argument | Evidence |
|---|---|---|
| One contraction can catch up with every reduct | [Finite extensions](research/claims/C002.md) | [Strategy.A](formal/FrontierResearch/Strategy.lean) |
| Conversion orbits can meet at a common reduct | [Redirect at a certified center](research/approaches/A004.md) | [Joining.C](formal/FrontierResearch/Joining.lean) |
| One orbit can list a whole conversion class | [Join finite chains](research/claims/C004.md) | [Enumeration.E](formal/FrontierResearch/Enumeration.lean) |
| No total common-reduct selector exists | [Fixed right input](research/claims/C005.md) | [noTotalSelector](formal/FrontierResearch.lean) |

The [precise statements](research/problem.md) matter. Church-Rosser here permits expansions. Enumeration needs one seed per class. The last result concerns a function defined on all pairs, even nonconvertible ones.

## What is stronger

* No total algorithm can give a [deadline for either meeting index](research/claims/C011.md), even with the other input fixed.
* A covering seed exists for each class. [No total algorithm can select it](research/claims/C012.md), even with correctness required only on closed inputs.
* The same joining algorithm works for any [nonempty finite family](research/claims/C006.md) of mutually convertible terms. Members can take different numbers of steps.
* The unrestricted enumeration and joining algorithms can introduce free variables. The [closed-only constructions](research/claims/C007.md) keep every intermediate term closed.
* Even fixing one closed input, no total algorithm can bound the size of the smallest common reduct on joinable closed pairs. Lean [translates recursive programs](research/claims/C008.md) and checks the argument on a [bijective numbering of terms](research/claims/C009.md).

The [combined theorem](formal/FrontierResearch.lean) uses finite recursive programs on arithmetic tree codes for all four statements. The [effectiveness proof](research/claims/C010.md) covers the original strategies and their closed-term versions. See the [formal scope](formal/README.md) and [independent AI review](reviews/uniform.md). No priority or external peer review claim is made.

## Where the results extend

[Three abstract theorems](research/claims/C013.md) separate the assumptions that give cofinality, enumeration and joining. The proofs apply beyond lambda calculus.

**Can both orbits use contractions alone?** [This stronger question](research/questions/Q005.md) remains open here. We have [reduced it to closed terms](paper/proper-forks.md). The only meetings we need to force are between convertible recurrent terms that each admit two different steps changing the term. A term is recurrent if all its reducts can return to it.

[One program per computable radius](research/claims/C022.md) joins all classes where these forks have overlapping reduction balls at that radius. Every total computable test of conversion fails on some such forks. This still leaves room for orbits to meet arbitrarily late. A [counterexample on numbers](research/claims/C019.md) rules out an argument using the general graph properties alone.

[A counter inside the term](paper/clock.md) lets one fixed strategy join whole classes even when no computable deadline suffices. These classes encode arbitrary beta conversion. The counter is part of the input or appears after reduction. Arbitrarily late meetings may still be needed [outside this family](research/claims/C024.md).

[One strategy](research/claims/C026.md) now combines the counter with a second test. It also joins every class in which repeatedly contracting all current redexes in parallel never returns to an earlier term. Only classes with repetition and no counter of the specified form lack a guarantee. See [pages 8–9](output/pdf/contractions.pdf#page=8).

## Check the proof

With Lean 4.33.1 and Python 3, run `./formal/check.sh`. This compiles from scratch, compares the exact axiom sets and replays the kernel. See the [paper build](paper/README.md), [paper review](reviews/exposition.md), [formal review](reviews/limits.md), [research state](STATE.md), [index](research/INDEX.md) and [contribution guide](CONTRIBUTING.md).

AI-assisted project based on the [frontier research template](https://github.com/mhenglein/frontier-research-template).
