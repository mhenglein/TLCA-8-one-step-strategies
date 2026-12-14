# Review of a repeatedly passed argument

14 December 2026 · Internal AI review · [Issue 76](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/76) · [Proof](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/d883e4074c94df49c2772b995593ef1100113755) · [Paper](../paper/contractions.tex)

## Scope

The [original item 2](../research/problem.md) permits expansions. [Q005](../research/questions/Q005.md) permits only contractions at reducible inputs. [Q006](../research/questions/Q006.md) asks for a sufficient path condition. Section 18 reduces that condition. Neither direction of the reduction states that the condition is necessary for a strategy.

## Independent reconstruction

A fresh reader read the statements of the original problem and Q005–Q006 and the manuscript before opening Lean. The reader reconstructed projection through protected parallel steps, the surviving passage after a loss and the impossibility of applying the unique marker. Inserting an argument gives two coordinates. Because a filling need not have a unique decomposition, periodic representatives require a second argument about bounded sizes at arbitrarily late returns. The reader reconstructed the two possible orders for avoiding paths and the return from both shapes to the original argument.

The reader asked for explicit treatment of the two periods, uniqueness at a surrounding redex, finite variable support in each coordinate and the order of moves. The revision gives the development equations for arbitrary fillings. It records why a surrounding contraction cannot lose or duplicate the marker, how the two free-variable supports bound the indices and which coordinate moves first. For a finite periodic set one can delete it all, so the local predicate fails while the global premise has no obligation there. The reader checked the revised passages and found no remaining mathematical objection. The last wording change identifies Z as the argument of the intervening root step.

## Independent source and proof check

A separate reader compared the original scope, full beta and weak head definitions and proof dependencies at d883e40. The [quantifier on reducts](../formal/FrontierResearch/PassVisit.lean#L14) includes the source. The [prefix quantifier](../formal/FrontierResearch/PassOften.lean#L11) includes every finite prefix. The reader checked binder lifting, ordinary and parallel separation and the periodic image in both directions. The paper's set equalities pair splitPath with both and splitMember with combine. They make no claim that the filling map is injective.

In [descent](../formal/FrontierResearch/PassDescent.lean#L40) the smaller periodic witness need not be closed. The proof of [the cycle test](../formal/FrontierResearch/PassCriterion.lean#L34) uses the earlier reduction to closed root redexes. The reader flagged the alternating head steps for clarification. Only the step from U(q) takes q. Reading an argument under the binder of V(b) undoes a shift. The formal avoidance path checks each edge source. When needed one adds the finitely many forbidden endpoints to the exceptions.

The [three controls](../formal/FrontierResearch/PassControls.lean) test a single passage, a second applied occurrence and a transient head prefix at a development-fixed term. Independent exploratory checks had identified the last issue and the passive example Ω b. The full two-state argument also contracts the root. The extension to arbitrary transient lengths in [A026](../research/approaches/A026.md) is on paper.

No unresolved dissent. The readers did not run the build. See [the separate clean replay](../results/passage.json) and [combined publication checks](../results/passage-paper.json).
