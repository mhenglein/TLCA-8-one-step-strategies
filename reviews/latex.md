# LaTeX edition review

13 December 2026 · [Issue 36](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/36) · [Checked edition](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/75e7e78b6377315658071b733a3e3948c99815ac/paper) · [Build evidence](../results/latex.json)

## Mathematical reading

An independent internal AI reader compared both LaTeX papers with [the original statement](../research/problem.md), [Q005](../research/questions/Q005.md) and the checked results. The reader found no fatal error or mismatch. Three comments on [the first edition](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/137415e834f970cf3fc83ab29af4a4fcc337a35f) led to clarifications.

* The reader requested a seed claim specific to E. We state that case and retain the stronger result. [Seed.lean, noFinder](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/70ce1e48a663bd2157737add945fba1f14c28f79/formal/FrontierResearch/Seed.lean#L86) quantifies over an arbitrary fixed orbit map. Even correctness on closed inputs contradicts total effective selection. This resolves the difference in scope.
* The first page now states the deadline quantifiers and links [lateMeetings](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/70ce1e48a663bd2157737add945fba1f14c28f79/formal/FrontierResearch/MeetingTime.lean#L72). With expansions permitted, both indices are delayed for meetings **at common reducts**. The theorem includes existence of such a meeting.
* The [working paper](../paper/contractions.tex) explicitly requires the initial cofinal contraction strategy to be total recursive. See [Clock.improve](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/d31cadf2f66f648626601e81d7b3f6f478f35123/formal/FrontierResearch/ClockCode.lean#L80). Q005 remains open.

The integrator checked the changes against these declarations after the independent reading. Earlier [original](exposition.md), [fork](proper-forks.md) and [counter](clock.md) reviews remain separate.

## Production and verification

The original paper previously used a Python typesetter. The new build uses two editable LaTeX files and [one local style](../paper/tlca8.sty). All references are inline. We retained the A4 layout, four sections, worked examples and 34 original PDF links. The two extra links on page 1 lead to the seed and deadline results. A separate seven-page working paper covers the four proof notes through C024.

The [build command](../paper/README.md) reproduced the PDFs byte for byte in a clean source archive. We rendered all eleven pages using Poppler, inspected equations, margins and annotations, checked the three revised pages again and compared the other eight renders byte for byte. Of 98 embedded links, 56 distinct pinned code locations were checked with git at the cited commits. Current repository paths were present. Seven distinct external documents returned HTTP 200 after redirects. A responding URL alone does not validate a mathematical claim. The [source notes](../sources/README.md) record the evidence and its limits.

No formal source changed in this edition. The [314-entry check](../results/clock.json) covers the same Lean tree. No publication outside the repository or external peer review is claimed.
