# Review of the simplification and two limits

13 December 2026. Internal AI checks on [6db0945](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/6db094561a158a17a7d51d30efa6df78fa39ac71/formal). See [the timing proof](../research/claims/C011.md) and [the seed proof](../research/claims/C012.md).

## Type and verification checks

[Independent Lean statement](../formal/FrontierResearch/Contracts.lean) at [70ce1e4](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/70ce1e48a663bd2157737add945fba1f14c28f79). It expands the program graph, the conversion relation and the domain of computation. The source text and the mathematical intent still need human interpretation.

Three independent changes in temporary copies of the expected type each produced Lean's `Type mismatch` at the application of `tlcaEight`. They restricted the binary computation law to convertible inputs, exchanged the class and seed quantifiers, or dropped the second reduction witness. The unchanged file compiles. These checks test accidental drift in the interface. They do not defend against changing a primitive definition and its tests together.

Eight lightweight tests exercise failed compilation and replay, altered tool versions, unknown or cyclic imports, unreachable modules, renamed or missing declarations, extra output and forbidden axiom allowances. The real check uses the same script in CI and locally.

## Independent reading

The read-only reviewer of 6db0945 checked the fixed-stage lookup, ordering of the shared source in the enumeration proof, inverse laws, guard and input domains. The reviewer found no material proof defect.

The main objection concerned vacuity. Two arbitrary recursive maps might never meet. The general timing result concerns any meeting accompanied by both reduction proofs. For the concrete C, `lateMeetings` supplies an actual meeting and constrains **every** such meeting on the same input. The claim and paper use this stronger, nonvacuous reading. They do not assign a lower bound to first intersection without reduction witnesses.

The reader also checked the direction of the seed quantifiers and the closed restrictions. `Seed.full` and `Seed.restricted` keep the existence theorem. The negative statement concerns one algorithm selecting seeds across classes. It already fails if correctness is only requested on closed starts. The legality checks still use exactly one contraction for A on a reducible input, and a contraction in either direction for E and C.
