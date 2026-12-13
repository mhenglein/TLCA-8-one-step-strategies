# Follow-up review of TLCA 8

13 December 2026 · [Issue 11](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/11) · [Proof revision](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/e885f8369a7c31ccdbd56b81137e246a870efa07/formal)

The reviews below are internal AI checks with separate reading tasks. They extend the [earlier review](recheck.md). No human review or publication assessment is implied.

## Source and formal definitions

A fresh reader checked the TLCA question and the CMU report against the targets, the unrestricted strategies and the restricted variants. [Source notes](../sources/README.md) give the page references. In particular, §4 asks for one existential seed per conversion class. Section 5 requires both reductions to the meeting point and allows expansions. In §3 the proposed two-input function is total even when the condition on its answer does not apply.

The old phrase about closed terms allowed the reading that the same E and C preserve closedness. The erasing expansion example alone would show only a possible bad step. [C007](../research/claims/C007.md) shows that the actual functions can leave closed terms. The reader accepted the counterexamples and the replacement graph for closed inputs. The shared meeting proof uses one certificate argument on both domains.

## Objection about computability

The reader initially objected that `pairProgram` only transports a program already given in the template presentation to a lambda realizer. It does not convert every conventional syntax-code algorithm to that presentation. This is correct. The first inspection also found unfinished numerical operations and no combined audit. Those observations concerned the work in progress.

[Issue 12](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/12) led to a direct proof. [C009](../research/claims/C009.md) uses a bijective coding with recursive constructors. The numerical proof does not depend on template conversion or any enumeration of programs. The composition arguments in `Code` form a tuple indexed by `Fin k`. Induction over a finite tree is sufficient for the compiler. No operation reads an infinite sequence or calls an oracle.

After inspecting the numeric theorem the reader asked for a direct connection to a term-valued function and inclusion in the build and receipts. The reader rechecked [EffectiveOnCodes and noTotalSelector](../formal/FrontierResearch.lean) at e885f83, the build list, the audit and [receipt](../results/strengthened.json). The reader found no remaining mathematical or quantifier objection. The formal conclusion is for the explicit coding, plus the general constructor and size hypotheses. No invariance under arbitrary recodings is claimed.

## Reconstruction from the paper

A different reader started with the question and paper before checking Lean. For [C002](../research/claims/C002.md) they reconstructed projection by two triangles and the argument at the first new key of an old route. For [C003](../research/claims/C003.md) and [C004](../research/claims/C004.md) they checked the finite-center argument, the two omitted prefixes, and the restriction to closed conversions. They found no material gap. They also checked the revised page 4 with [C008](../research/claims/C008.md) and [C009](../research/claims/C009.md). The function b is constructed first, using its input as a subtree code. Only then is R chosen to compute the composition with the proposed bound. This avoids circularity.

The reader identified three wording issues. Page 2 now specifies a beta step when invoking parallel reduction. Page 3 uses a finite stage of a growing cover for the center test. The earlier text bounded individual syntax codes instead, which also works mathematically but differs from the implemented test. Page 4 now requires a total recursive function on all natural numbers and explicitly states the size property of the chosen bijection. The reader did not run the build.

## Verification

The integrator rebuilt a clean Git clone of e885f83 without a project cache. All 107 exact inventories, including the original 43, agreed. Fresh kernel replay passed. The direct impossibility theorem and the bijection proofs use only `propext` and `Quot.sound`. The executable strategies also depend on `Classical.choice` in proofs. The [program appendix](../research/claims/C008.md) distinguishes forward correctness on defined computations from divergence reflection. No test of finitely many terms establishes an unbounded claim.

The separate infrastructure run reports `INFRASTRUCTURE_ONLY`. It tests the repository and registered experiments. The mathematical check is [formal/check.sh](../formal/check.sh).
