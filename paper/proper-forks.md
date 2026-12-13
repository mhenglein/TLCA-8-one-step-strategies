# Only closed forks with two changing steps need to meet

13 December 2026 · [Q005](../research/questions/Q005.md) · [Lean statement](../formal/FrontierResearch/ProperRule.lean) · [Equivalence](../formal/FrontierResearch/ProperJoin.lean)

**Question.** Is there a single total recursive strategy on untyped lambda terms whose orbits intersect for every convertible pair? In this note we require one beta contraction on every reducible input and the identity on every normal form. We allow steps under binders. No call receives history. The [original TLCA joining problem](../research/problem.md) permits expansions.

A contraction *changes* a term if its result differs from its source, modulo renaming bound variables. A *proper fork* has at least two distinct immediate reducts different from itself. A term is *recurrent* if all its reducts reduce back to it. Write $D(x)$ for all reducts of $x$, including $x$, and $x^\star$ for its complete development.

**Theorem 1.** Q005 is equivalent to the existence of one total recursive map $h$ on term codes with the following obligations on **closed inputs only**.

1. If a changing contraction exists, take one. Otherwise fix the input.
2. For each closed $x$, some $h^i(x)$ belongs to $D(x^\star)$.
3. For any two convertible closed recurrent proper forks $x,y$, some $h^i(x)$ equals some $h^j(y)$.

Indices can be zero and need not agree. There is no behavioral condition on open inputs. Computation must still be total. Condition 2 is automatic on recurrent terms, with $i=0$. We have no proof that one map meets all three conditions.

## Removing self-loops

Given a solution $f$ of Q005, change its value only where $f(x)=x$ and a changing step exists. There take the first changing step in the finite list of contractions. This is effective. Every old orbit point still occurs. For an old step from a point already visited, either the new map follows it, or the old step stays at that point. Induction proves the claim even after a repaired choice. All meetings survive. In particular the new strategy meets $x^\star$ from $x$, and that meeting is a reduct of $x^\star$. This gives 1–3. [Lean](../formal/FrontierResearch/ProperRule.lean)

Conversely suppose $h$ satisfies 1–3. On closed terms 1 is legal even for a term whose only contraction is to itself. Conditions 1 and 2 imply **cofinality** there. For every $y\in D(x)$ some iterate from $x$ belongs to $D(y)$. Induct on the path from $x$. If the last step is $u\to y$, the induction gives an iterate $w\in D(u)$. By [projection](../formal/FrontierResearch/Strategy.lean), $y$ reduces to $w^\star$. Use 2 at $w$ and continue the same orbit. A reduct of a closed term stays closed.

## Lifting to open terms

Use de Bruijn indices. Let $d(x)$ be the least number of extra outer lambdas that closes $x$. It is $i+1$ at a variable of index $i$, the maximum at an application and the predecessor with floor zero at a lambda. Let $L_k$ prefix $k$ lambdas. Forward reductions from $L_k(x)$ preserve all $k$ binders. Adding or removing that fixed prefix preserves and reflects single steps and finite paths. It also preserves recurrence and proper forks. [Lean](../formal/FrontierResearch/ProperScope.lean)

At input $x$, set $k=d(x)$. Run $h$ once at $L_k(x)$, then strip $k$ lambdas. This defines a total recursive legal map $g$. Recompute $k$ at every step. For example $(\lambda z.I)\,v$ loses its free variable $v$, while $(\lambda z.z\,z)\,v$ duplicates it. With $v$ at index 4 the required prefix drops from 5 to 0 in the first case and stays at 5 in the second.

The number $d$ cannot increase along a beta path, by preservation of scope. On any $g$-orbit it eventually stops decreasing. From a point $u$ where it has stabilized at $k$, induction gives

$$
  L_k(g^i(u))=h^i(L_k(u)).
$$

Given any $y\in D(x)$, choose a point $u$ on the orbit from $x$ after stabilization. Confluence gives a common reduct $t$ of $u$ and $y$. Apply closed cofinality to $L_k(u)$ and its reduct $L_k(t)$. Stripping the fixed prefix from the resulting path gives an iterate from $u$ below $t$, hence below $y$. Thus $g$ is cofinal everywhere. We never compute a stabilization time. [Lean](../formal/FrontierResearch/ProperLift.lean)

Two convertible recurrent terms reduce to one another by confluence and recurrence. Thus they have the same $d$, and every descendant retains that value. If both are proper forks, condition 3 and the displayed identity give an intersection of their $g$-orbits.

For arbitrary convertible recurrent terms, take a path each way. Ignore self-steps. If $g$ follows one of the paths to its end, we have a meeting. Otherwise the first disagreement on each path gives two distinct changing steps at the same term. Both such terms are recurrent proper forks, and they are convertible. Their orbits meet by the previous paragraph. Consequently $g$ meets the hypothesis of the [recurrent-fork reduction](recurrent-forks.md). That theorem supplies a strategy joining all convertible pairs, possibly different from $g$. [Lean](../formal/FrontierResearch/ProperJoin.lean)

## A stronger unconditional guarantee

**Theorem 2.** Fix any total recursive radius $b(u,v)$ on term codes. There is one legal cofinal total recursive strategy on all terms that always takes a changing step when available. It joins every convertible pair except possibly in classes with two distinct recurrent **proper** forks $u,v$ whose beta balls of radius $b(u,v)$ are disjoint. A ball consists of all terms reachable in at most that many steps. This guarantee needs no assumption from Theorem 1.

Delete self-loops from the successor lists. This is computable and preserves finite reachability by dropping stationary steps. The same complete development and projection law therefore work. Apply the [finite-table construction](contractions.md#1-protect-the-choices-already-made) to these lists, keeping the original beta balls for its comparisons. The exceptional keys must have two different remaining successors. The resulting map fixes vertices without a changing step, which is legal in the original system. [System](../formal/FrontierResearch/ProperSystem.lean) · [Program](../formal/FrontierResearch/ProperBound.lean)

**A strict gain at radius zero.** Let $R=\lambda x y.y\,x\,x$, $\Omega=(\lambda t.t\,t)(\lambda t.t\,t)$ and $T(s)=\lambda z.z\,\Omega\,s$. Consider

$$
  A=T(R\,R\,R),\qquad B=T((\lambda y.y\,R\,R)\,R).
$$

The full successor lists are $[A,B]$ and $[B,A]$. Removing self-loops leaves $[B]$ and $[A]$. Thus both terms are recurrent. Their zero-radius balls are disjoint and both were forks in the [earlier guarantee](../research/claims/C017.md). Neither is a proper fork. No other terms are reachable, so Theorem 2 covers the entire class already at radius zero. This separates the two guarantees. The earlier program could still have succeeded here. [Lean controls](../formal/FrontierResearch/ProperExamples.lean)

**Limit.** Every comparison satisfying [the Lean predicate `Switch.Decider`](../formal/FrontierResearch/SwitchDiagonal.lean) makes an error on a pair of distinct closed recurrent proper forks. The predicate requires computable input families to give a computable Boolean output family. This includes any total recursive binary program on term codes that answers yes by returning 1. Compose it with the two input codes and compare the result with 1. The [short Lean derivation](../reviews/proper-forks.md#binary-comparisons) uses `C.binary` and `C.eq`. In the [earlier diagonal](contractions.md#2-no-computable-radius-suffices), each switch input can start applying its layer or unfold the recursive call inside it. The first step removes an application of the layer. The second retains that application and changes the body. The two reducts and the source are pairwise different by their syntax. The same diagonal therefore works on the smaller set. Ball overlap is sound, so any proposed total recursive radius misses a convertible pair there. This supplies no bound on when a strategy's orbits can meet. [Lean](../formal/FrontierResearch/ProperLimits.lean)

### Why reduction order does not affect the diagonal

In the [switch construction](contractions.md#2-no-computable-radius-suffices), returning a numeral means having a finite beta path to that Church numeral. No preferred evaluation order is assumed. Here is the invariant used to exclude any unexpected meeting in the zero case.

For $j$ steps remaining, [the relation $F_j$](../formal/FrontierResearch/SwitchPrefix.lean) compares two syntax trees. Match the same variable on both sides, two applications componentwise, or two abstractions through their bodies. One more rule permits matching a marked call $G$ on the left with any approximation $A_m$ on the right for $m\ge j$. Here $A_0=\lambda a n.\Omega$ and $A_{m+1}=L(A_m)$. Different occurrences can use different depths.

Suppose $F_{j+1}(s,t)$ and $s\to s'$. Then some $t'\in D(t)$ satisfies $F_j(s',t')$. Indeed, if the step is in a marked call, its sole possibility unfolds $G$ to $L(G)$. The approximation already has one layer, so use zero steps there and match the remaining call at depth $m-1$. Otherwise copy the step, lowering the depth requirement on untouched subtrees. At an ordinary root contraction, simultaneous substitution of related terms preserves the relation by induction on its rules. Under a binder, shift both substituted terms together. The marked calls and approximations are closed, so this shift leaves them alone. Erasing a variable discards its marks and duplicating it creates copies, each still meeting the same depth requirement.

Any finite path to an abstraction would therefore give a path to an abstraction from a sufficiently deep approximation with the same arguments. The marked-call rule cannot match a left abstraction. Yet in the zero case every such approximation applied to the program and numeral reduces to $\Omega$ by induction on its depth. This contradicts confluence, since an abstraction remains an abstraction and $\Omega$ only reduces to itself.
