# It suffices to join recurrent forks

13 December 2026 · [Question Q005](../research/questions/Q005.md) · [Lean theorem](../formal/FrontierResearch/TailProgram.lean) · [Earlier results](contractions.md)

A *strategy* here is one total recursive map on all untyped lambda terms modulo renaming of bound variables. It sees only its current input, fixes normal forms and otherwise performs one beta contraction, including under a binder. A contraction may reproduce its source. Write $D(x)$ for the set of reducts of $x$, including $x$.

**Theorem.** The following existence statements are equivalent.

1. Some strategy joins every convertible pair. That is, $f^i(x)=f^j(y)$ for some $i,j\ge 0$ whenever $x$ and $y$ are convertible.
2. Some strategy $h$ is cofinal on every term and joins every convertible pair of recurrent forks.

Cofinal means that for each $y\in D(x)$ some $h^i(x)$ belongs to $D(y)$. A term is *recurrent* if all its reducts reduce back to it. A *fork* has two distinct immediate reducts. In 2 both inputs must themselves be recurrent and be forks. They need not come from a common predecessor in one step. The same $h$ must work on the entire domain.

**The gap.** We have proved this reduction. We have yet to construct or refute the strategy in 2. The [original TLCA question](../research/problem.md) allows expansions for joining. Here even the strategy in 2 uses contractions alone.

## From the guide to a finite test

Statement 1 implies 2. Join $x$ to any reduct $y$. The meeting point lies in $D(y)$. For the converse, assume 2 and call $h$ the guide. We will construct a possibly different strategy.

**First observation.** In a conversion class containing a recurrent term $t$, every member reduces to $t$. Indeed, by confluence it reduces to a reduct of $t$, which can return. By cofinality its guide orbit visits $D(t)$. Every member of $D(t)$ is recurrent, since it reduces to $t$ and every further reduct can return via $t$.

Two recurrent terms in the class reduce to each other. Follow a path from each to the other until the guide first disagrees with the path. If either path is followed to its end, the orbits meet. Otherwise both disagreements occur at recurrent forks. The orbits meet by 2. Thus **the guide already joins the whole class**. This argument says nothing about meetings in classes without recurrent terms. [Proof in Lean](../formal/FrontierResearch/TailGuide.lean)

**Permanent choices.** Keep a finite table of legal assignments with at most one successor at each key. Write $R$ for the relation that permits just that successor at a key and every beta step elsewhere. Fixed paths use only the assignments. We retain ordinary *safety*. Each key $u$ has an $R$-path into $D(u^\star)$, where $u^\star$ is the complete development. We use two [previously proved facts](contractions.md#1-protect-the-choices-already-made).

* In a safe table, for any $v\in D(u)$ there is an $R$-path from $u$ into $D(v)$. This is relative cofinality.
* In a class without recurrent terms we can safely extend the table within that class, fixing paths from the two requested terms to a common term. This also serves the first term $x$, assigning it if reducible and fixing a path from it into $D(x^\star)$.

**The additional test.** For each key $u$, require a positive integer $k$ such that

$$
  h^i(u)\ R^*\ h^k(u) \qquad (0\le i<k).
$$

Call $k$ a checkpoint. At a free term, 1 is always a checkpoint. A normal form uses the empty path. The witnesses for one finite table are finite paths and integers.

**Why every intermediate point matters.** Take $V=\lambda a b.\,a\,b\,a$ and $T(s)=\lambda z.\,z\,\Omega\,s$ where $\Omega=(\lambda t.t\,t)(\lambda t.t\,t)$. Let $X=T(V\,V\,V)$ and $Y=T((\lambda b.\,V\,b\,V)\,V)$. Each contracts to the other and also to itself. The [four-term calculation](../formal/FrontierResearch/Contractions.lean) shows that every reduct of either term returns to both. On these two terms take a guide that swaps them. Elsewhere use the [cofinal strategy](../research/claims/C002.md). Until reaching one of the two terms, the orbit is unchanged. Once it reaches either, confluence joins that term with any reduct of the input. From the common reduct we can return to both terms by recurrence. Thus the change preserves cofinality. Fixing the two self-loops would pass safety and the test from $i=0$ alone, with $k=2$. The two terms could never meet. Our test rejects the loops and accepts the swap. [Checked example](../formal/FrontierResearch/TailControls.lean)

## Extending the table

**Two consequences of the test.** Checkpoints exist arbitrarily far along each orbit. Concatenate two successive certified segments. Every earlier point can reach the first endpoint and then the second. Points in the second segment already have paths to its end. Now if guide orbits meet, both starts have $R$-paths to a common term. Take a checkpoint on the first orbit beyond the meeting. Its endpoint occurs on the second orbit too. Take a checkpoint on the second orbit strictly beyond that occurrence. Both starts can reach this last endpoint. [Lean](../formal/FrontierResearch/TailReach.lean)

Consider a requested convertible pair $x,y$. Extend choices only in their class. Paths in other classes remain available.

**Case 1. The class has no recurrent term.** Use the ordinary safe extension above. In fact every safe table passes our additional test in this class. To see this for $u$, move down from $u$ past every key in turn. If a key is reachable, go there and then to a descendant unable to return to it. Such a descendant exists by nonrecurrence. Previous exclusions persist. This gives a cone free of keys. The guide enters it by cofinality, say at position $l$.

For each $i<l$, relative cofinality gives an $R$-path from $h^i(u)$ to some reduct $w$ of $h^l(u)$. By cofinality the guide reaches a reduct of $w$. Its index may be less than $l$, but all subsequent guide points are also reducts of $w$. Inside the free cone all beta steps are permitted. Take one positive index beyond $l$ and all these finitely many indices. Every earlier point can reach it by $R$. [Lean](../formal/FrontierResearch/TailExtend.lean)

**Case 2. The class contains a recurrent term.** Start with that term and bring $x,y$ and all keys of this class to a common $R$-destination $w$, one start at a time. This works by the first observation and the two consequences above, since each new destination is in the same class. Every destination stays recurrent. We can move $w$ to any later checkpoint along its orbit.

Install the paths to the chosen checkpoint backwards as in the [earlier construction](../formal/FrontierResearch/ProtectInstall.lean). If a path encounters a temporary key, reuse its installed suffix. Old choices are respected because the paths were permitted. The result has fixed paths from both starts and every key of the class, including new keys, to the chosen endpoint. Such a table is safe in this class because every development there reduces to the recurrent endpoint.

We need one more property of the final endpoint $z$. For every key $u$ of this class, $z$ must have an allowed path to some $h^k(u)$ with $k>0$. Then every earlier point can follow the guide until it reaches that target or encounters a key. At a key it can use the fixed path to $z$ and the promised path from $z$. This proves the checkpoint test. [Lean](../formal/FrontierResearch/TailHub.lean)

* **If the orbit of $w$ repeats**, choose a checkpoint on the cycle. Every orbit in the class meets the cyclic orbit. After that meeting it follows the same cycle, so it visits this endpoint at a positive index. The promised path can be empty. If $x$ is still free and reducible, then $x$ is the endpoint. Assign any legal step there. All fixed paths to it still work, and the empty path already reaches a reduct of $x^\star$.
* **If the orbit never repeats**, choose a checkpoint so late that its entire future, starting there, avoids $x$ and all original keys. This is possible since that list is finite. After installation, the future may still cross temporary keys. Move the endpoint forward along the guide past all keys of the installed table. At each move write the guide step at the current endpoint, replacing any temporary choice there. All fixed paths to the old endpoint can stop on their first visit to it and then take the new step. This also handles a path that passes a later temporary key on the guide orbit before visiting the current endpoint. When that key becomes the endpoint, apply the same first-visit argument to the updated path. No original choice changes. At the final endpoint $z$ the whole remaining guide orbit is permitted. Every orbit in the class meets this orbit. Advancing once more at a meeting gives the required positive index. And $z\ne x$, so the fixed path from $x$ has assigned its first step.

In either case we have served $x$, fixed a meeting, and preserved both tests. [Orbit lemmas](../formal/FrontierResearch/TailOrbit.lean) · [Moving the endpoint](../formal/FrontierResearch/TailMove.lean)

## One total recursive strategy

Start with the empty table. At stage $n$ visit all pairs in the finite syntax enumeration through depth $n$. Every pair appears again at every sufficiently late stage. If a common reduct and two paths appear within the stage search, request their meeting. Otherwise request the first term with itself. Search without a preset bound for a finite extension witnessing safety, service, a fixed meeting and the additional test. Enumerate tables and all certificates together by increasing depth. The case analysis above proves termination. The search never tests which case holds.

Every input is served by the stage where it first appears with itself. Compute that stage from the input, run the schedule through it, and read the assigned step or fix a normal form. Assignments persist, so every fixed path is followed by this single map. Every convertible pair is eventually requested by confluence and exhaustive enumeration. This proves 1.

[Search and scheduling](../formal/FrontierResearch/StrictSchedule.lean) · [Numerical implementation](../formal/FrontierResearch/StrictProgram.lean) · [Checkpoint program and equivalence](../formal/FrontierResearch/TailProgram.lean)
