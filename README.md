# TLCA 8 · Effective one-step strategies

[Four-page paper](output/pdf/one-step.pdf) · [Technical appendix](research/appendix.md) · [Combined Lean theorem](formal/FrontierResearch.lean) · [Original question](https://tlca.di.unito.it/opltlca/problem8.pdf) · [Source guide](sources/README.md)

**All four results transfer under Statman’s definitions.** The first three give algorithms. The fourth proves that no algorithm can always return a common reduct on convertible inputs and still halt on every pair. Lean checks one total recursive program for each positive result. The [clean verification](results/forks.json) passed 237 exact axiom checks and fresh kernel replay.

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

**Can both orbits use contractions alone?** [This stronger question](research/questions/Q005.md) remains open here. [It suffices to find one cofinal strategy joining all convertible recurrent forks](paper/recurrent-forks.md). A recurrent term can return from any reduct. A fork has two different immediate reducts. A [separate note](paper/contractions.md) gives a program for each prescribed size bound on a recurrent component. It also handles all classes without a nontrivial recurrent component. [Every total computable comparison](research/claims/C018.md) misses or misclassifies some pair of closed recurrent forks. That leaves room for a strategy that meets arbitrarily late. A [counterexample on numbers](research/claims/C019.md) rules out an argument using the general graph properties alone.

## Check the proof

With Lean 4.33.1 and Python 3, run `./formal/check.sh`. This compiles from scratch, compares the exact axiom sets and replays the kernel. See the [paper build](paper/README.md), [paper review](reviews/exposition.md), [formal review](reviews/limits.md), [research state](STATE.md), [index](research/INDEX.md) and [contribution guide](CONTRIBUTING.md).

AI-assisted project based on the [frontier research template](https://github.com/mhenglein/frontier-research-template).
