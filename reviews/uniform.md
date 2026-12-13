# Numerical strategy review

13 December 2026. Internal AI reviews for [issue 14](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/14). The first combined snapshot is [977ea5c](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/977ea5c4a5946a8aa64b5a115d9c685ec08dc78a).

## Can a partial solver pass the test?

The independent reader of [Effective](../formal/FrontierResearch/Effective.lean) and [Compute](../formal/FrontierResearch/Compute.lean) checked 4e82ef7. Computation on an indexed family by itself constrains only those inputs. This is essential for the two guards in the chain search. The code runs a selected partial computation only on its own domain. The test supplied to least search runs on every candidate index. The reader confirmed that every smaller index must fail. In particular the selected result cannot depend on an arbitrary terminating bound.

## Can a lambda break the induction?

The reader of [Below](../formal/FrontierResearch/Below.lean) and [Binder](../formal/FrontierResearch/Binder.lean) checked the sum of the coordinates and the first-coordinate tie breaker at 7f7e68b. At a lambda the second coordinate increases by one. At an application it stays fixed. Both cases have strictly smaller pair code. This reader helped explore an earlier alternative for scope and size, and reviewed the separate paired induction.

The reader pointed out proof-level choice for the inverse in that version. The axiom audit counts such dependencies. The theorem proves that a finite program exists. It does not extract the program as a printed numeral.

## Kernel check

A clean archive of 977ea5c passed `LEAN_NUM_THREADS=2 bash formal/check.sh` with 123 exact axiom inventories and fresh kernel replay. The public theorem is [tlcaEight](../formal/FrontierResearch.lean). The classical logic in some proofs concerns existence or properties of programs. The instructions in the program model are the constructors of [Recursive.Code](../formal/FrontierResearch/RecursiveCode.lean).

## Independent check of the complete statement

A fresh internal reader inspected 977ea5c from the problem and code. The single program witness in Eff.C precedes the universal input quantifier. The proof of effective_iff uses surjectivity to remove the possible partial domain. The five witnesses use guarded minimization. The negative theorem quantifies over one total binary program, including its outputs off the convertible pairs. The reader found no mismatch.

The reader identified a limit. The program schemes are defined explicitly in this repository. Their equivalence to other machine models is standard mathematical background, outside the checked proof. The repository neither translates them to an external machine library nor prints a compiled program index. These are separate tasks from exhibiting a program in the stated schemes.
