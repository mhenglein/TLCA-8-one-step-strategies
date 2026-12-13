# Plan

13 December 2026 · Codex TLCA-8 · base 37aa0f9 · exploratory

1. A001 fixes the [quantifiers](problem.md) from the CMU report. Recheck for later proofs before any priority assessment.
2. A002 models one contraction, parallel reduction and marked positions in Lean. Test substitution under binders, self-loops, duplication, nesting and erasure. Require full contextual beta and both directions of the step specification.
3. Q001 tests whether finite tables can be extended with certificates using complete developments. An existential infinite construction may justify termination, but the output must come from finite search on the input.
4. Q002 and Q003 use fresh wrappers to turn finite conversions into paths avoiding a finite table. Test normal endpoints, cycles and when previously separate components merge. For Q002 require actual common reducts. For Q003 prove coverage from a single seed.
5. Q004 tests a growing reduct family against a total proposed selector. Prove a lower bound for every reduction order, including computations inside arguments before the head fires.

For each route, stop and record a counterexample if an invariant fails. A proof must cover all terms, include a computability argument and survive independent source and proof review. Check exact theorem dependencies, replay from clean source and link each theorem in the paper. Publish no conclusion from finite tests alone.

## Outcome

C002 implements the certificate search. C004 implements the chain extension. For C003 the final proof uses [A004](approaches/A004.md) to redirect that enumeration at certified centers. C005 uses a single program covering every input pair. [Exact declarations](../formal/FrontierResearch.lean) and [the clean replay](../results/all.json) cover the four targets. The earlier cycle construction is historical. Any future work on reduction-only meetings must state a separate problem.
