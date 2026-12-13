# How far can one contraction take us?

13 December 2026 · [Q005](../research/questions/Q005.md) · [Lean proofs](../formal/FrontierResearch/ProtectBeta.lean) · [Comparison theorem](../formal/FrontierResearch/SwitchDiagonal.lean)

**Question.** Can one total recursive function on untyped lambda terms choose a single beta contraction at each reducible term, fix each normal form and make the orbits of every convertible pair intersect? The two indices may differ and may be zero. Each call sees only the current term. We allow reduction under binders and use de Bruijn indices to identify bound-variable renamings. The [original TLCA problem](../research/problem.md) permits expansions for joining. See the [source notes](../sources/README.md#contraction-only-question) for the distinction between this question, existence without computation and algorithms using multiple steps per call.

**Partial answer.** Fix any total computable radius $b(u,v)$ on pairs of term codes. There is one total recursive contraction strategy, cofinal everywhere, which joins every convertible pair except possibly in classes containing two distinct recurrent forks whose directed balls of that radius are disjoint. A term is *recurrent* if every reduct reduces back to it. A *fork* has at least two different immediate reducts. The ball contains all terms reachable in at most the given number of contractions.

**Limit.** Every such radius misses a convertible pair of closed recurrent forks. Every total computable yes-or-no test gives a wrong answer on some such pair. If all positive answers are sound there, the error must be a false negative. This leaves the strategy question open. The orbits may meet arbitrarily late.

## 1. Protect the choices already made

Write $D(t)$ for all reducts of $t$, including $t$. The complete development $t^\star$ contracts all original redexes in parallel. We use the [parallel triangle and projection](../research/claims/C002.md). If $a$ reduces in parallel to $b$ and by any finite path to $c$, then $b$ reduces to $c^\star$.

**Return test.** A term $t$ is recurrent exactly when $t^\star$ reduces to $t$. Necessity follows from development. For sufficiency induct on a reduction from $t$. If its current end $u$ reduces back to $t$, project its next step across this return. The new end reduces to $t^\star$ and hence to $t$. This is a finite positive certificate. The beta criterion is due to Böhm and Micali, as reported in [Sekimoto and Hirokawa, Lemma 1.4](../sources/README.md#contraction-only-question). We use the projection proof above. [Lean](../formal/FrontierResearch/DirectedBeta.lean)

**Commitments.** A finite table fixes at most one legal outgoing step at a term called a key. Let $R$ allow only the fixed step there and every beta step elsewhere. A *fixed path* uses only table entries. A table is safe if each key $u$ has an $R$-path into $D(u^\star)$. We use two proved facts about [safe tables](../research/claims/C002.md).

* Whenever $u$ reduces to $v$, **some** $R$-path from $u$ reaches $D(v)$. Other allowed paths may miss it forever. This is relative cofinality.
* We can extend the table safely to assign a requested reducible $x$ and fix a path from $x$ into $D(x^\star)$. Call this serving $x$.

Call a class *exceptional* if it contains two recurrent forks missed by the ball test. This can be witnessed from any member. Confluence and return give a path from that member to each fork. Supply both paths, both return certificates and the two pairs of different outgoing steps. Disjointness is a finite check.

Maintain one extra rule. Whenever two keys pass the ball test, even before we know whether either is recurrent, their fixed paths already meet or their class has a witness of exception. The empty table qualifies. In a class without exception, all recurrent fork keys therefore already meet.

**Why this is enough.** In such a class any two starts still have $R$-paths to a common term. If there is no recurrent term, begin at a common reduct and move past each reachable key in turn to a descendant unable to return to that key. A finite list suffices, since earlier exclusions persist. Relative cofinality brings both starts into the resulting key-free cone. Confluence joins them there.

Otherwise choose a recurrent fork key $t$ if there is one, and any recurrent term if there is none. Each start reduces to $t$. Relative cofinality gives access to a descendant of $t$. Try to follow a return path to $t$. The first forbidden step, if any, starts at a recurrent fork key. Indeed the assigned successor differs from the forbidden one and every descendant of a recurrent term is recurrent. So either both paths reach $t$ or we can use the fixed meetings among recurrent fork keys. [Lean](../formal/FrontierResearch/ProtectReach.lean)

**One extension.** For a requested convertible pair $x,y$, first consider a class without exception. Obtain a common $R$-destination $w$ for $x,y$ and every old key of their class. Begin with $x^\star$ as a further start and join one new start at a time to the current endpoint. Then $w$ is below $x^\star$.

If $w$ is recurrent, install the paths backwards. Keep every old entry and reuse a suffix whenever a new key has already been assigned. All new keys have fixed paths to $w$. An old safety path intercepted at a new key can continue to $w$, since the development of its start reduces to that recurrent term.

If $w$ is not recurrent, $w^\star$ cannot return to $w$. Follow an $R$-path from $w$ to its first point $z$ in $D(w^\star)$. Freeze this path backwards first, then attach the other paths. All new keys lie outside this cone. An intercepted safety path continues to $z$. Confluence gives a common descendant of $z$ and the required development. Old relative cofinality at $z$ reaches a reduct of this common descendant without encountering any new key. Safety follows. [Installation](../formal/FrontierResearch/ProtectInstall.lean)

In either case all keys in the class now have fixed paths to the endpoint. If reducible $x$ is still unassigned, its path was empty and $x$ itself is the endpoint. Give it any step. An old safety path that encounters $x$ has already succeeded there, by projection and $x^\star\to^* x$. The extra rule holds because new assignments are confined to this class and positive ball tests imply conversion.

For an exceptional class simply serve $x$ and retain the exception witness. The extension can be confined to this class by dropping unrelated new entries. This selection only proves existence. [Extension](../formal/FrontierResearch/ProtectExtend.lean) · [Invariant](../formal/FrontierResearch/ProtectRule.lean)

**One program.** At stage $n$ take all ordered pairs in the finite cover at depth $n$. Use a bounded positive probe for a common reduct. On success require a fixed meeting or an exception witness. Otherwise process $(x,x)$. Always serve $x$. Enumerate finite extensions and certificates until all requirements hold. The preceding argument guarantees termination, without deciding which class is exceptional. Each actual join is eventually witnessed. Assignments persist, so to answer at $x$ it suffices to replay through the first cover containing $x$. Serving all terms yields cofinality by the same projection argument. [Scheduler](../formal/FrontierResearch/StrictSchedule.lean) · [Numerical program](../formal/FrontierResearch/StrictProgram.lean) · [Tests](../formal/FrontierResearch/ProtectCode.lean)

**Example.** Take $V=\lambda a b.a\,b\,a$ and $X=\lambda h.h\,\Omega\,(V\,V\,V)$ with the usual self-reducing $\Omega$. Its [four reducts](../formal/FrontierResearch/Contractions.lean) all return to $X$. Taking the self-loop at two different vertices gives disjoint orbits. Radius four protects this whole class. More generally, for each fixed $n$ one program works simultaneously on all classes reaching a recurrent term with at most $n$ descendants. A shortest path inside the component does not repeat a vertex. [Lean](../formal/FrontierResearch/ProtectBall.lean)

## 2. No computable radius suffices

Let $I=\lambda x.x$, $S=\lambda r x y.r\,y\,x$, and write $\bar e$ for the Church numeral of $e$. Use left-associative application and define

$$
 M(a,n)=a\,I\,n\,(\lambda z.S)\,I,\qquad
 L(q)=\lambda a n.M(a,n)\,(q\,a\,n).
$$

The binders are fresh. Set $W=\lambda w.L(w\,w)$ and $G=W\,W$. The only step of $G$ gives $L(G)$. Compare
$X=L(G)\,a\,n\,I\,S$ with $Y=L(G)\,a\,n\,S\,I$ for closed normal $a,n$. Each can either start applying the layer or contract the inner $G$. These are different reducts.

If $a\,I\,n$ returns zero, $M$ reduces to $I$. Each term reduces to its own predecessor with $G$ in place of $L(G)$. If it returns one, $M$ reduces to $S$ and each term reduces to the other predecessor. The complete development of each predecessor is exactly the corresponding test term. In both cases the predecessors return from their developments, so the two test terms are recurrent. In the second case they are convertible. [Switch and recurrence](../formal/FrontierResearch/SwitchCore.lean)

**Why the first case cannot join.** We must exclude all other reduction orders. In identity mode $G\,a\,n$ cannot reduce to a lambda. Replace $G$ by $A_k$, where $A_0=\lambda a n.\Omega$ and $A_{k+1}=L(A_k)$. Each $A_k\,a\,n$ reduces to $\Omega$.

For every finite reduction of the actual term, a sufficiently deep approximation simulates it. With $j$ steps left, mark copies of $G$ by approximants of depth at least $j$. A contraction inside a marked call must be its sole unfolding. Spend one level and take zero steps on the approximate side. Every other contraction can be copied. The relation is closed under binders and substitution, since calls and approximants are closed and each duplicated mark still has enough depth. An actual lambda at the root always matches a lambda. Hence a lambda reduct would give a lambda reduct of an approximation that also reduces to $\Omega$. This contradicts confluence, since lambdas remain lambdas and $\Omega$ contracts only to itself. [Finite simulation](../formal/FrontierResearch/SwitchPrefix.lean)

The same exclusion applies to $L(G)\,a\,n$, a reduct of $G\,a\,n$. The first normal argument stays in place, since its function never becomes a lambda. Their application thus never becomes a lambda either. Both arguments stay in place through every reduction. Their orders differ, so $X,Y$ have no common reduct. [Pair proof](../formal/FrontierResearch/SwitchPair.lean)

**Diagonal.** In Lean, `Decider` requires the test to take computable families of two terms to a computable family of Booleans. A total recursive binary program on term codes with outputs zero and one satisfies this by composition and comparison with one. Given such a test, define a numerical program on $e$ that decodes $e$ as $a$, takes $n=\bar e$, and returns zero if the test accepts $X,Y$, one otherwise. Use the [recursive compiler](../formal/FrontierResearch/RecursiveCompiler.lean) to represent this program by a closed term $r$. Make a closed normal literal $a$ by replacing each application $p\,q$ recursively with $i\,p'\,q'$ for one fresh variable $i$, then abstracting $i$. Thus $a\,I\to^*r$. Now take $e$ to be the code of this very literal. Either answer of the test is wrong on a pair of closed recurrent forks.

Apply this to the test for intersection of two finite balls. A positive answer always gives conversion, so it must miss a convertible pair. This proves the limit. It supplies no pair on which a proposed contraction strategy is forced to fail forever. [Formal diagonal](../formal/FrontierResearch/SwitchDiagonal.lean)

## 3. Where a general argument fails

The remaining issue is how to commit to successors before a connection between recurrent terms has appeared. A [separate abstract graph](../research/claims/C019.md) shows why confluence, effective finite branching and a development satisfying projection alone cannot suffice. Its two origins each offer two arms. A program can inspect the chosen arms and place a bridge on the two unused arms. The origins become connected, yet returning to an origin forces the same choice again. The [formal counterexample](../formal/FrontierResearch/BarrierNat.lean) uses graph edges. Transferring this obstruction would require a proof of confinement under **all** contextual beta steps. A positive answer could exploit the structure of those steps to keep a common route available.
