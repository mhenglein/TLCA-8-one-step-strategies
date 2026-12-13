# First reader and objections

13 December 2026 · issue 7 · independent AI reader, no source edits

The reader started from the TLCA sheet and CMU report, then used the paper at 7e01cf9 before any Lean inspection. The reader distinguished the additional pair strategy from the function on pairs, identified the §5 conversion requirement and noted that the transfer must specify full beta. A second pass examined the revised PDF with SHA-256 prefix 2812c652. This was a critical review, not blanket approval.

## Objections, revisions and disposition

1. **Certificates.** The reader wanted explicit coverage of each new key and effective termination. The second pass accepted the finite search argument and requested that the suffix argument include a start on the path itself. Page 2 now states this explicitly. [System.preserve](../formal/FrontierResearch/Cofinal.lean) proves it for arbitrary u. An earlier independent reviewer suggested fixing only the first edge. That alone would not secure a permanent witness. System.install and System.preserve handle all edges together. Neither proof treats arbitrary repetition as recurrence.
2. **Cycles.** The reader gave the counterexample of closing a two-edge orbit through (λx.x) y, which cannot then reach y. This is a genuine failure of an unrestricted return rule. The algorithm only closes a cycle through the canonical point of a finite beta-closed component. The second pass accepted the restriction for enumeration but asked why all cycle vertices reduce to that point. Page 3 now says mutual reachability is by beta reduction. For any convertible t, join t and c by beta confluence. Closure puts the join in S. Mutual beta-reachability takes the join back to c. This covers wrappers even when their connecting edges are expansions. The invariant applies to cycles. An unfinished path need not already have a link to a permanent reduct.
3. **Enumeration.** Fresh bridges are only between distinct chains. Fresh tails are extended in one direction. Reflexive requests give totality and requests with the least member give coverage. The reader withdrew the cycle objection for this algorithm.
4. **Boxes.** The reader asked whether a syntactic copy of N could have come from the program rather than the argument. The argument requires no assumption about its origin. With zero surviving boxes the projected term is the unchanged final syntax aᵏ N, free of b regardless of how it arose. As it would have to reduce to aⁿ b this is impossible. The final draft makes this case and the preserved outer binder explicit.

The last clarifications are the integrator's response. Do not attribute assent on them to the reader. Formal coverage and release status are tracked [separately](../STATE.md).

The final paper uses [a different proof of item 2](../research/approaches/A004.md). See the [later review](recheck.md).
