# Technical appendix to One step at a time

[Four-page paper](../output/pdf/one-step.pdf) · [Exact question](problem.md) · [Source and edition notes](../sources/README.md) · [Combined theorem](../formal/FrontierResearch.lean)

For a concrete example, let I = λx.x. The term I I reduces to I. From I there is no contraction. An enumerator can leave I by expanding it to I I, while a cofinal reduction strategy fixes I. This distinction between the two step rules is essential. Statman's 1996 report §§1, 4 and 5 supplies the conventions. The following details support the arguments on pages 1 to 4.

## 1. What the computer gets

Use natural-number de Bruijn indices. At depth k an index below k refers to a binder. Larger indices represent free variables in a fixed enumeration. Thus the same algorithm works on open terms. We write #t for the numerical code and |t| for the number of syntax nodes.

    T(n)   = n(n+1)/2
    P(i,j) = T(i+j) + i
    #vᵢ    = 3i
    #λt    = 3#t + 1
    #(u v) = 3P(#u,#v) + 2

Decode the tag modulo three. For an application, find the unique diagonal d with T(d) ≤ p < T(d+1). Its two coordinates are p − T(d) and d − (p − T(d)). Both child codes are smaller than the parent code. Induction gives a bijection and |t| ≤ #t + 1. In particular #I = 1 and #(I I) = 14. See [TreeSyntax](../formal/FrontierResearch/TreeSyntax.lean).

One unary strategy program must compute #f(t) from #t for all t. It cannot access an original input, another orbit, a proof of convertibility or a stored table. The negative statement quantifies over a single binary program defined on **all** pairs. The common-reduct condition is required only on convertible pairs.

[Recursive.Code](../formal/FrontierResearch/RecursiveCode.lean) consists of zero, successor, projections, composition, primitive recursion and strict minimization. The last operation returns i when the test terminates with zero at i and returns a positive result at every smaller argument. A total program for F has a run with output y exactly when y = F(input). [Contracts.four](../formal/FrontierResearch/Contracts.lean) expands the program quantifiers and the conversion relation independently of the public aliases.

## 2. Why the witnesses are total recursive

The key distinction is between an internal search with a certified domain and the public function, whose domain is every code. [Eff.C](../formal/FrontierResearch/Effective.lean) says that **one** unary program, chosen before any family index, produces the specified value at every represented input. A subroutine may have a narrower domain than the caller. A proof of membership contributes no bits to the input.

**Branching.** A strict composition that computes both alternatives before selecting one could diverge. Instead, for each branch use primitive recursion for zero or one iteration according to its guard. Zero iterations return a dummy zero without calling that branch. Exactly one branch runs, and adding the two numeric outputs gives the required answer. The two branch premises need only hold on the corresponding subdomains. See `mask` and `C.casesBool`. This matters when an unverified pair of terms might have no connecting path.

**Lists.** Encode the empty list by 0 and a nonempty list by 1 + P(head code, tail code). This code bounds the length. For a list of code k, iteration i computes the right fold on the suffix starting at position k − i. Initially it is empty. Positions beyond the end contribute nothing. At i = k the entire list is covered. This gives map, concatenation, all, any and first match, with the first match taken in the specified order. See [ListCode](../formal/FrontierResearch/ListCode.lean).

**Binders.** Compute values at states (t,d), where d is the number of binders traversed. The natural measure P(#t,d) strictly decreases in every recursive call. At an application, d stays fixed and the subterm code drops. At a lambda, d increases by one but the first coordinate drops by at least one. If their sum stays equal, the smaller first coordinate breaks the tie. At the smallest abstraction λv₀ the sum is exactly equal. Looking only at the sum would fail here.

For a given outer input, build a list of values at smaller measures in increasing order. Decoding supplies each next state. Every recursive request is now a lookup into the prefix already built. This argument gives [course-of-values recursion](../formal/FrontierResearch/Below.lean) and its [binder rule](../formal/FrontierResearch/Binder.lean).

**Substitution.** Under d binders a variable i < d stays bound. For i ≥ d use the ordinary substitution at i − d and lift its result by one, d times. For β with argument a, the ordinary substitution sends 0 to a and j+1 to vⱼ. Induction on d proves this formula for the iterated lifted substitution. A separate traversal shifts free indices past each binder. As a check, reducing (λ.λ.v₁) v₀ gives λ.v₁. The argument stays free. [SyntaxCode](../formal/FrontierResearch/SyntaxCode.lean) also computes term size, closedness, all contextual contractions and complete development.

## 3. Where the searches stop

A finite cover at depth n contains a finite list of terms. Every term is present at all sufficiently large depths. Take variables below the next depth, abstractions over the preceding list and applications of two members of that list. Products and finite words again admit such covers. Walks are words of vertices after the starting point. The empty walk witnesses equality even at stage zero.

A probe accepts only genuine witnesses. If the asserted fact holds, the probe accepts at every sufficiently large stage. Conjunction takes the maximum of two bounds. For finitely many obligations use the maximum of their bounds. For an existential statement, fix one witness in the proof and pass both its cover threshold and its test threshold. A successful search increases the depth until the **first** successful test and returns the first matching item at that depth. The proof in [Compute](../formal/FrontierResearch/Compute.lean) records all earlier failures. A bound used to prove termination never becomes an input to the strategy.

* **A.** For each vertex x, the extension lemma on page 2 provides a finite extension with certificates. The program checks all old entries, legal single-valued choices, safety at every key and a fixed path into D(x*). It checks assignment unless x is normal. A shortest path is used only to prove existence. The search does not have to recognize shortest paths. Replay through the batch covering x. See [CofinalCode](../formal/FrontierResearch/CofinalCode.lean).
* **E.** At stage n run through pairs from the cover and act only on certified paths. The construction on page 3 proves that a finite extension exists. The actual search may pick any first certified extension. It checks that both endpoints have successors and a common chain head whose code is at most both endpoint codes. This suffices even if the table contains other new edges. For input x use the first cover depth k containing x. The pair (x,x) is there and the empty walk passes. The batch therefore assigns x, so a lookup in table k+1 succeeds. Every later table agrees. See [Graph.assigned and Graph.entry](../formal/FrontierResearch/Chains.lean) and [ChainCode](../formal/FrontierResearch/ChainCode.lean).
* **C.** Check only the bounded center tests on immediate reducts at depth #x. Each candidate set is finite. Check closure by generating the complete step list of every member. Verify all return paths and the rank comparison. Failure of this finite test gives no information about whether a center exists. In that case use E(x). See [Positive](../formal/FrontierResearch/Positive.lean).

For the closed variants, preserve closedness status across each conversion edge. The resulting graph still admits fresh wrappers. Closed convertible endpoints are connected by a closed path through a common reduct. The programs are total on all terms even though the promised properties of the restricted versions concern closed starts. See [Closed](../formal/FrontierResearch/Closed.lean).

For the outer witnesses, a program on term codes is total on numbers since every number decodes. This is [effective_iff](../formal/FrontierResearch/Compute.lean). The proof uses the specified recursive schemes directly. It proves the existence of finite program codes. It does not print compiled indices, compare execution costs or mechanically translate to an external machine model.

## 4. Two details of the diagonal

**Why a box survives.** Only the last N in U a N starts marked. Its argument is the whole box. If an enclosing redex duplicates it, each surviving copy is tracked separately. A substitution cannot enter a box through an external bound variable. The only free variable of a box is the distinguished a, shifted as needed. The projected variable b is shifted too. In the application case, a boxed function is never an abstraction. Hence an unboxed contraction crossing the boundary is impossible. Induction gives the projected reduction on page 4. In aᵏ N, the subterms of the form aʲ N are nested, so there is room for at most one surviving disjoint box. If there is none, all reducts of the result lack b. Confluence with the normal form aⁿ b excludes this. See [Boxes](../formal/FrontierResearch/Boxes.lean).

**Why there is no circular program definition.** Define q(e) by computing the syntax underneath the outer lambda and then adding the lambda tag. The builder inserts the code e as data. Its value on codes of open terms need not describe a closed term. Only after composing with the proposed bound do we represent the resulting total recursive function by a closed R. Choosing e = #R now gives a closed X. Induction on a successful run suffices for the [representation theorem](../formal/FrontierResearch/RecursiveCompiler.lean). No claim about the translation of divergent runs is used. The checked [arithmetic diagonal](../formal/FrontierResearch/TreeCode.lean) also applies with any numbering satisfying the [constructor and size hypotheses](claims/C009.md).

## 5. Consequences for time and seeds

**No recursive deadline.** Fix any computable deadline b(#x). Compute both orbit prefixes, from x and from the fixed B, up to and including that index. Add the largest node counts in the two prefixes. This is total recursive. The diagonal gives a closed x joinable with B for which every common reduct exceeds this sum. A genuine meeting exists for C, and both indices of every such meeting exceed the proposed deadline. The argument allows two different programs. It concerns encounters that are reducts of both inputs. See [the theorem and proof](claims/C011.md).

**No uniform seed.** Every closed class has arbitrarily large closed erasing expansions. Two distinct covering seeds would visit one another and hence lie on a finite cycle. Unbounded rank excludes this. Equality of selected seeds on closed inputs would therefore decide conversion to B. Run the search for a common reduct only on closed positive answers and return the input otherwise. This gives a total program whose output size contradicts the same diagonal. See [the formal argument and a finite two-seed control](claims/C012.md).

These consequences sharpen the original statements. They leave unchanged the allowed expansion steps for C and E, and the existence quantifier for the seed.
