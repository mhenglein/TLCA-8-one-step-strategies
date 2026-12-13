# Research state

[Four questions](research/problem.md) · [Plan](research/PLAN.md) · [Issues](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues)

The [four-page draft](output/pdf/one-step.pdf) argues that all four transfer for full beta under the [CMU definitions](sources/README.md). C002–C005 are ordinary proofs under review. **No machine-checked resolution is released.**

## Open obligations

1. Check the proof against the original definitions and reconstruct each argument independently. In particular check the empty-path case, cycles, seed quantifier and survival of a marked argument.
2. Implement effective witnesses and prove the computational statements in Lean. Audit axioms, controls and clean kernel replay.
3. Recheck later literature and the proceedings edition before release.

## Ownership

Codex TLCA-8 integrates the ledger and paper under issue 7, starting at 09f2ef7. Issues 2-5 cover the separate proofs. Issue 6 covers the beta formalization. See issue comments for branch revisions and path releases.
