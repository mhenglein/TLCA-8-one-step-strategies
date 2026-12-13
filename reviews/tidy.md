# Paper and branch audit

13 December 2026 · [Issue 39](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/39) · [Starting point](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/d09f45689a29dde43642a1eb2d60b3e1c6a82ee3) · [Revised papers](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/3b1b35c8eda6e4beb9a4ac5039dd81967bc108bb/paper)

## Disposition of research

Of 36 original public heads, 35 were completed topic branches. Every one matched the corresponding local tip and was an ancestor of the public default branch. No unmerged commit needed recovery. We checked the claims in issues 1–38, including the release of the earlier file ownership in the still-open [Q005 discussion](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/23). No pull requests, tags, releases or stashes were present. Neither the documentation nor issue links depended on a topic branch. The closed issues and their commits remain available.

Before retirement we checked the live tips and ancestry, local changes, untracked and ignored paths, locks and submodules. The only ignored files in the finished worktrees were Python bytecode caches. We retired the 35 branches and their separate clean worktrees. GitHub confirmed the removal. We kept main, the active [block investigation](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/38) and this documentation attempt separate. The [issue](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/39) records the final integration and readback.

* [C002–C005](../research/problem.md) have [Lean proofs](../formal/FrontierResearch.lean). The second uses expansions. See the [primary paper](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/3b1b35c8eda6e4beb9a4ac5039dd81967bc108bb/output/pdf/one-step.pdf).
* The [working paper](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/3b1b35c8eda6e4beb9a4ac5039dd81967bc108bb/output/pdf/contractions.pdf) reports partial progress through [C026](../research/claims/C026.md). The [graph obstruction](../research/claims/C019.md), [comparison limit](../research/claims/C022.md) and [nonrepeating result](../research/claims/C025.md) retain their separate scopes. A strategy with no exceptional class remains open.
* No proposed proof in issue 38 is used here. We preserved the active worktree and its uncommitted files.

## Independent reading and response

An internal AI reader compared the two LaTeX papers and four Markdown files at the starting commit. The reader had no write access in this task and ran no builds. The two papers answer different questions. None of the four notes duplicates a paper. We retained the linked paths, removed repeated introductions and replaced independent theorem numbers with claim references where they could be confused with the working paper.

| Supplement | Material kept beyond the paper |
|---|---|
| [Finite comparisons](../paper/contractions.md) | Exception witnesses, safe extensions, the switch and the graph limit |
| [Guide](../paper/recurrent-forks.md) | Checkpoint test, failure of an initial-point check, moving endpoints and scheduling |
| [Closed inputs](../paper/proper-forks.md) | Erasure, the two-term control and the proof for arbitrary reduction orders |
| [Counter](../paper/clock.md) | Counter encoding, recovery grammar, reset rules and the untagged boundary |

We adopted the reader’s three wording suggestions. Page 1 of the primary paper makes totality on all pairs and the restriction of correctness to convertible pairs explicit, including the fixed-input bound. The lead of the working paper specifies tagged classes. The comparison supplement distinguishes an erroneous comparison from a failed meeting.

## Verification

[Clean build evidence](../results/tidy.json) records the paper revisions and hashes. We checked the page layouts, including both changed first pages, and compared all PDF links with the starting revision. The scoreboard path remains [output/pdf/one-step.pdf](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/3b1b35c8eda6e4beb9a4ac5039dd81967bc108bb/output/pdf/one-step.pdf). The formal sources are unchanged from the [354-check replay](../results/rays.json). No new Lean run or experiment was needed for this documentation change.
