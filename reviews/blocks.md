# Independent readings of the periodic comparison theorem

13 December 2026 · [Issue 38](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/38) · [C027](../research/claims/C027.md) · [C028](../research/claims/C028.md) · [C029](../research/claims/C029.md)

**Outcome.** The proof gives a sufficient comparison condition and unconditional coverage. We did not find a comparison with no false alarms on periodic pairs or an unconditional solution of [Q005](../research/questions/Q005.md). Two independent internal AI readers checked the mathematics and the definitions separately. Neither ran builds.

## First reading before Lean

The mathematical reader saw the problem, Q005 and the working paper only. They reconstructed the proof from pages 10–12 without opening Lean or previous reviews.

1. Try to follow a whole parallel step by ordinary steps. At a reachable strong key the remaining target is in its finite ball. The block of shifts at this key gives the block of reachable phases. This applies whenever every key reached from a start is strong.
2. A path to a periodic term gives at least one marked phase for each such start. From a mark at i one obtains a block starting n positions after i+1 and having length n+1. If two sets of marks are disjoint, the last mark of one set before a longest run of the other must skip the whole run and then give a longer one. The mark need not be adjacent to that run.
3. If one start can reach a key without the strong condition, follow its fixed route from a cycle. A start encountering only strong keys can reach a phase of that very cycle. With two non-strong keys the ordered comparison rule gives the meeting.
4. Backward installation keeps a common point for all the requested terms and cycle phases. The positive search needs finite witnesses only. For the singleton example the reader obtained H, J, I G and I H, with an optional leading I for the parallel outcomes of I H. Two development rounds give I H. In the second example, development shortens the chain by one and appends one identity.

The reader asked us to make explicit the role of free starts, nonemptiness of the mark sets, why non-strong keys can use a cycle, and how false alarms permit ordinary service. We revised the proof at [5a2cec3](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/5a2cec330ff9ec956942150cf3bfdc34f4c81a00/paper/contractions.tex). Page 12 now also explains simultaneous depth bounds for the search, the converse for the finite certificate and why all reducts of the example return. The last point follows from the return criterion on page 2.

## Declaration and quantifier review

The formal reader inspected the Block modules at [c38469f](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/c38469f0a167e4fd132ea2d8d5a195908ffb7ddf/formal/FrontierResearch) against the stated problem. They checked the ordered coverage hypothesis, both kinds of table condition, positive numerical tests, preservation inside and outside the current class, and the contradiction removing the exception from [Block.sufficient](../formal/FrontierResearch/BlockProgram.lean).

* The reader flagged a potential difference between a class containing a false alarm and the start reducing to both witnesses. We checked that they are equivalent here. Every periodic point is recurrent. Confluence and return send any class member to that point. [Flag.move](../formal/FrontierResearch/BlockRule.lean) proves transfer in either direction. For arbitrary witnesses without recurrence this inference would need a separate argument.
* [Detector](../formal/FrontierResearch/BlockProbe.lean) requires a uniformly computable depth test. The paper distinguishes its ordinary bounded simulation observation from the actual Lean interface. For the unconditional radius result the code is supplied explicitly in [BlockBounds](../formal/FrontierResearch/BlockBounds.lean).
* The initial strategy is legal and cofinal. The stronger conclusion about taking a changing step uses the later repair in `uniform`. Periodic means a positive return by complete developments. An ordinary return path alone does not meet this hypothesis.

## Limits and checks

A separate read-only attack did not find a periodic comparison. It confirmed the infinite family, the failure of synchronized cycle overlap as a test, and the difference between finding a positive path and stopping on negative instances. The limit example concerns radius zero. It gives no universal separation of orbits.

[Fresh replay](../results/blocks.json) passed 411 exact inventories. The first 354 reports are identical to the previous audit. Both papers [reproduced](../results/blocks-paper.json) byte for byte. The new pages and opening page were visually inspected. All 150 PDF link annotations were checked, including 108 distinct pinned declaration links. The original four-page PDF is unchanged from issue 39.
