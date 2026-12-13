# Review of the fixed redex counterexample

13 December 2026 · [Question 45](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/45) · [Independent reading 51](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/51) · [C037](../research/claims/C037.md)

**The counterexample holds.** A root contraction preserves conversion of the whole term and changes both component classes. This refutes both proposed implications. The general strategy question and the sufficient comparison test remain open.

## Independent reconstruction

A separate internal reader received the proposed terms before reading the new Lean file. The reader reconstructed both developments of T, obtained dA = F and dF = λx.x A, then checked d(A Z) = Y and dX = X, dY = Y. In the ordinary step F A → I (A Z), the value substituted is A. Using its development instead would change the calculation.

The reader verified the two separations. No reduct of λx.x A can become the identity. The argument A is a lambda, while A Z reduces to a recurrent application. Both endpoints are closed untagged proper forks. The reader then compared [the proof](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/af40adbf1fa66ad49554b279791119e655360b1f/formal/FrontierResearch/RootPair.lean) with [Proposition 11.3](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/d38755fbec1165c4885aa59be4db8b8713ce3c9c/output/pdf/contractions.pdf#page=16). There was no mathematical objection or reported loss of readability. This was an internal source review. The integrator performed the builds and page inspection.

Two details raised for clarity follow directly from the definitions. In the argument for the second separation, B reduces to Y by serialization of the parallel development dB = Y. This need not be a single contraction. The closedness fields in [Proper.Pair](../formal/FrontierResearch/ProperLimits.lean) imply closedness of both immediate parts because [ClosedAt](../formal/FrontierResearch/Diagonal.lean) distributes over application.

## Falsification and formal checks

The first candidate mistakenly left a redex under a binder undeveloped. The [attempt record](../research/approaches/A017.md) preserves this failure. For the repair an independent calculation on de Bruijn trees checked all six equations and the ordinary root substitution. It was a diagnostic. The result depends on the Lean proof, with no search bound.

* [Root.delay and Root.root](../formal/FrontierResearch/RootPair.lean#L25) check the syntax by definitional equality and the root constructor. [Root.forks](../formal/FrontierResearch/RootPair.lean#L32) exhibits changing steps under a binder and in an argument as well as the root choices.
* [Root.left and Root.right](../formal/FrontierResearch/RootPair.lean#L40) use [Proper.reaches](../formal/FrontierResearch/ProperJoin.lean#L33), which derives ordinary reachability **to the recurrent target** by confluence and return. Neither proof assumes recurrence of A or F.
* [Root.counterexample](../formal/FrontierResearch/RootPair.lean#L66) combines these facts with [DirectedBeta.certificate](../formal/FrontierResearch/DirectedBeta.lean#L15) and [Clock.outside](../formal/FrontierResearch/ClockRange.lean#L46). All six new declarations use only subsets of `propext` and `Quot.sound`. The other 609 inventory entries are unchanged.
* The [proof receipt](../results/roots.json) records 615 exact axiom checks and a fresh kernel replay. The [paper receipt](../results/roots-paper.json) records the matching PDFs and standalone package. The first paper retains its dated proof links and byte-identical reading copy.

[C034](../research/claims/C034.md) and [C036](../research/claims/C036.md) remain unchanged. The earlier marked-term example has an application in function position, while the new terms have lambdas there. No result depends on cancellation of a beta substitution. The [next attempt](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/52) asks about access to cycles. It is independent of this counterexample.
