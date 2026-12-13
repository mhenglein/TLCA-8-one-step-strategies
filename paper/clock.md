# A counter inside a lambda term

13 December 2026 · [Q005](../research/questions/Q005.md) · [Lean theorem](../formal/FrontierResearch/ClockCode.lean) · [Limits](../formal/FrontierResearch/ClockResult.lean)

**Partial answer.** There is one total recursive one-step contraction strategy that joins every convertible pair in a family of classes encoding the entire beta conversion problem. No total computable function of the two inputs can bound both meeting times on this family. We use a counter already present in the term. How to join arbitrary inputs remains open.

Work with full beta reduction on untyped terms, including open terms, up to renaming bound variables. A *strategy* sees only the current term. It contracts one redex if possible and fixes normal forms. A beta contraction can give back the same term. Orbits meet if $f^i(u)=f^j(v)$ for some independently chosen $i,j\ge 0$. A strategy is *cofinal* if for every reduct $v$ of $u$, some point of the orbit from $u$ is a reduct of $v$. Reducts include the starting term.

Write $[c,x]=\lambda z.z\,c\,x$ and put

$$
 I=\lambda z.z,\qquad R=\lambda x y.y\,(x\,x\,y),\qquad
 D=R\,R,\qquad G=D\,I.
$$

The brackets insert both subtrees literally in de Bruijn syntax. An index zero at the root of $x$ thus refers to $z$. Write $\simeq$ for beta conversion. Call $u$ **tagged** if $u\simeq [G,x]$ for some $x$. The tag may be invisible in $u$.

**Theorem 1.** Given any total recursive cofinal strategy $f$, there exists a total recursive cofinal strategy $g$ joining every convertible pair of tagged terms. For every untagged $u$ and every $i$, $g^i(u)=f^i(u)$. We can start with the [cofinal strategy for TLCA 8](../formal/FrontierResearch/Strategy.lean).

## 1. Use an increasing counter

First allow states $(x,n)$ with exactly two kinds of move. Contract once in $x$ or increment $n$. A state reaches $(y,m)$ exactly when $x$ reduces to $y$ and $n\le m$. Thus convertible first components suffice for a common destination, by confluence and taking the larger counter.

There is a single recursive choice $P$ of one such move making all these pairs meet. Apply the [finite extension theorem, C015](../research/claims/C015.md). The states have bijective numerical codes by pairing, effective finite covers and computable finite successor lists. Use $(x^\star,n+1)$ as development, where $x^\star$ is the complete parallel development. This state is reachable. A move or development from $(x,n)$ has a parallel first component and counter at most $n+1$. Against any path to $(y,m)$ it therefore reaches $(y^\star,m+1)$ by [beta projection](../research/claims/C002.md) and $n+1\le m+1$. Finally, every state can escape to a descendant unable to return, by incrementing. This verifies the first sufficient condition in C015. [Clock.possible](../formal/FrontierResearch/ClockProduct.lean)

The point is to realize this irreversible choice of direction among **reversible** counter states. Set

$$
 H=(\lambda y.y\,(D\,y))\,I,\qquad
 C_0=G,\quad C_1=H,\quad C_{n+2}=I\,C_n.
$$

We have $G\to H\to I\,G\to G$. Therefore $C_n\to C_{n+1}$ by one contraction under any leading copies of $I$. These states are distinct. Strip leading applications of $I$, counting two for each, then add zero for $G$ or one for $H$. Check the result by reconstructing the term. The application headed by $z$ in the brackets can never contract. Each step affects exactly one subtree. Thus $P$ at $(x,n)$ gives one beta step from $[C_n,x]$, and the result is another such state. [Terms and splitting](../formal/FrontierResearch/ClockTerms.lean) · [Simulation](../formal/FrontierResearch/ClockDispatch.lean)

## 2. Recover from all other reductions

A different reduction order may unfold $D$ inside a lambda. We need a total test that accepts every reduct of $G$ and accepts only terms that reduce to $G$.

Let $A(t)$ count applications, including those under lambdas. Let $r(t)$ contract the root when this removes exactly one application in total. Otherwise set $r(t)=t$. Accept $t$ when $r^{A(t)}(t)=G$. Acceptance implies reduction to $G$. At an accepted $t\ne G$, the first reset must change $t$, since otherwise all iterates equal $t$. It makes one contraction and leaves an accepted term with count one smaller.

**Why every reduct passes.** For $a$ either $I$ or the current bound variable, use the grammar

$$
 F(a)\ ::=\ D\,a\ \mid\ (\lambda y.y\,F(y))\,a\ \mid\ a\,F(a).
$$

Each $y$ names the new binder. Substituting $a$ for the parameter of a term in $F(y)$ gives a term in $F(a)$ with unchanged application count. This follows by induction. The two possible arguments have no applications, and $D$ and the inner abstractions are closed.

The grammar is stable under each contraction. In the first form only $D$ contracts, producing the second form. In the second form an internal step stays in the grammar by induction, while the root gives the third form by substitution. In the last form only an internal step or removal of a leading $I$ is possible. Thus all reducts of $G$ lie in $F(I)$. Except at $G$ their root contracts and removes exactly one application. For the middle form this uses the substitution count above. Induction on $A(t)$ proves acceptance, since $r(G)=G$. In particular $G$ is recurrent, meaning that every reduct can return. [Grammar and substitution](../formal/FrontierResearch/ClockReturn.lean) · [Bounded test](../formal/FrontierResearch/ClockReset.lean)

**Example.** Unfolding $D$ under the binder of $H$ gives $J=(\lambda y.y\,((\lambda w.w\,(D\,w))\,y))\,I$. This is no $C_n$. The next reset gives $I\,H=C_3$. More generally we may need several calls to recover. Each call contracts once. [Checked example](../formal/FrontierResearch/ClockChecks.lean)

## 3. Join entire classes

Call a term active if it has the bracket shape and its first subtree passes the test. On inactive inputs use $f$. At $[c,x]$ active, use $P$ when $c=C_n$ for the recovered index. Otherwise take one reset in $c$. These operations are total recursive on term codes. The runtime uses the chosen product program and finite syntax tests. It never asks whether a term is recurrent or whether two terms are convertible. The test simulates finitely many resets internally. Only the chosen single step appears in the output. Every active orbit reaches a canonical state by the strict decrease during recovery. [Program](../formal/FrontierResearch/ClockCode.lean)

An orbit entering the active region starts at a tagged term, by the reset certificate. Conversely, if $u\simeq [G,x]$, take a common reduct $w$. Every reduct of $w$ is active by splitting and the grammar. If the orbit never enters, it agrees with $f$ forever. Cofinality of $f$ brings it to a reduct of $w$, a contradiction.

Thus both tagged inputs reach canonical states. Convertible bracket terms have convertible second components, by splitting paths to a common reduct. Hence $P$ joins their canonical states, regardless of their initial counters. On untagged inputs the orbits are unchanged. To see cofinality on tagged inputs, join each with any of its reducts. Legality makes the meeting point a reduct of both. This proves Theorem 1. [Entry and coverage](../formal/FrontierResearch/ClockCover.lean)

## 4. Meetings without a computable deadline

**Theorem 2.** One fixed total recursive cofinal strategy joins all convertible tagged pairs. For every total recursive radius $b$ on pairs of codes, some such pair of distinct closed recurrent proper forks has disjoint directed beta balls of radius $b(u,v)$. A proper fork has two different immediate reducts, both different from itself. A ball includes all terms reachable in at most the given number of contractions. Every meeting of this pair takes more than $b(u,v)$ calls on at least one side.

Indeed $[G,x]\simeq[G,y]$ exactly when $x\simeq y$. One direction uses splitting and the other uses congruence. Wrapping preserves closedness, distinctness, recurrence and proper forks. For recurrence, return in both subtrees separately. For forks, lift the two steps in the second subtree. Therefore a total comparison deciding conversion on these wrapped pairs would decide it on the pairs excluded by [C022](../research/claims/C022.md). Apply this to testing overlap of the finite balls. A positive result implies conversion, so the error must miss a convertible pair. Apply Theorem 1 **before** choosing $b$. [Preservation and diagonal](../formal/FrontierResearch/ClockRange.lean) · [Clock.unbounded](../formal/FrontierResearch/ClockResult.lean)

For each $b$ we can also start with the strategy of C022 and then [remove avoidable stationary steps](proper-forks.md), retaining every old orbit point. The resulting guarantee excludes only untagged classes with two distinct recurrent proper forks having disjoint balls at the prescribed radius. Theorem 2 strictly reduces the old exception for every $b$.

**What remains.** A recurrent application cannot be tagged. A common reduct with a bracket would be a lambda, and no lambda can reduce back to an application. The original [switch pairs](contractions.md) witnessing C022 are recurrent applications. The same comparison argument gives distant pairs outside the family for each $b$. This is a limit on the guarantee. It proves no failure of the strategy on those pairs. We cannot insert a counter by an arbitrary beta contraction, and projecting it away would lose the information used to make the next choice. [Both sides of the boundary](../formal/FrontierResearch/ClockChecks.lean)
