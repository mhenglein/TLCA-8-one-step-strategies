# Source and formal review

13 December 2026 · issue 7 · independent AI source reader

The second reader checked the TLCA sheet and Statman's CMU report against 7e01cf9. They agreed with the four quantifiers and the separation of the pair-valued strategy and reduction-only Church-Rosser variant. At 5481781 they inspected the beta definitions, triangle proof, finite-table argument and specialization. They found no semantic error in the cofinal strategy. They raised the following issues.

## Cofinality

The reviewed branch still had a template-only audit. The integrated proof at [afd7ad4](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/afd7ad4450583b580cc319b2954dcd26fa372592/formal) replaced it, added controls and passed [fresh replay](../results/cofinal.json). Probe.seek has a classical termination measure. Its compiled body performs finite test and increment, and the toy computation exercises both a normal input and a loop with an exit. The mathematical recursiveness argument is coding by finite trees, lists, bounded enumeration, and terminating unbounded search. A formal translation to a machine model is outside that audit. Read the executable definitions and the exact axioms together.

## Dissent on Church-Rosser conversion

The reader judged C003 incomplete because a conversion path does not give a reduction witness, and the current table's terminal components need not be beta closed. Both cautions are correct. The proof uses two different graphs. The following details clarify why those failure modes do not apply.

* First search the unrestricted beta trees of x and y until a common term d is reached. These are two reduction witnesses obtained **before** adding wrapper paths. From d explore **all beta successors**, ignoring the strategy table except for a membership test. Keep a visited set. Unless we encounter an unassigned vertex, we exhaust the queue after at most as many distinct vertices as assigned keys. On exhaustion every beta successor of every visited vertex was visited. This computes exactly D(d), independently of any conversion edges.
* If we stopped early at z, the stored beta paths x →* d →* z and y →* d →* z already certify the directional requirements. If we exhausted the queue, a terminal component of the **full beta graph on D(d)** is nonempty, closed under every beta step and mutually reachable by beta reduction. Take its least vertex z. The same two witnesses exist. No component of the strategy table is used to infer closure.
* For a pre-existing certified cycle through c, the witnesses come from confluence instead. For either input t, join t and c by reduction at r. The certified set contains c and is beta closed, hence contains r. Its members reduce to one another, so t →* r →* c. This applies to every future input in the class, including all wrapper nodes.
* Finally connect the free tips by fresh **conversion** edges to the already certified target. These supply the orbit equalities only. A fresh path to an unassigned vertex cannot form a cycle. A path to a cycle just enters it. The only other operation closes a path from the chosen z back to z, so its cycle contains z with the certificate already obtained. At no point is a reduction inferred from a conversion edge.

The reader did not endorse this response. A separate Lean verification of C003 remains open.

## Other two results

The reader found the enumeration argument credible and requested formal checks on chain preservation and wrapper search. They agreed on totality in C005 but wanted a box-survival proof. [The subsequent box argument](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/fa89835/formal/FrontierResearch/Boxes.lean) checks the lower bound for arbitrary actual reductions. The numerical argument is a separate obligation.

## Later disposition

The above is the review of the first construction. The [replacement](../research/approaches/A004.md) separates directional proofs from visits and is checked in [Joining](../formal/FrontierResearch/Joining.lean). The [numerical argument](../research/claims/C005.md) now uses one program on all inputs. See [recheck](recheck.md).
