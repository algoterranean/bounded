# L3c · Local search relative to earlier answers · cycle 5

**Claim record, revision 1.** L, requested reviews X and Z. Mathematical proof for independent review. Dependencies M0, [L1, L3 and L3a](logic.md), [L3b](delta.md). The v1 verifier, deadline and code syntax stay fixed. All oracles below are external to the native table.

## Statement and negation

For every finite family A of standard-true total bounded open FP search relations, possibly empty, and every fixed finite list H of polynomial local search problems relative to earlier choices as specified below, the following are equivalent.

1. Some deterministic polynomially clocked oracle machine R satisfies ∀ standard e ∀ coherent choices h for (A,H), W₂(e,Rʰ(e)).
2. Some deterministic polynomially clocked oracle machine D making at most one query to A and none to H satisfies ∀ standard e ∀ legal choices a for A, W₂(e,Dᵃ(e)).
3. U + Tot(A) proves L₂.
4. U(A,H) + I(A,H) proves L₂.

Tot(A) is the set of ordinary totality axioms. U(A,H) contains all universal closures of open formulas true for **every** standard coherent choice in the expanded FP oracle language. I(A,H) is all bounded induction in that language, including parameters. No fixed choice receives privileged axioms.

Negation means some such A,H have different truth values among 1–4. In particular a counterexample to the elimination 1 ⇒ 2 needs a successful R and, for every allowed D, a valid code and legal a defeating D. Invalid codes are covered by the constant word 0. Every witnessed failure counts on any formula. No planting promise occurs.

Taking A empty eliminates **all** the local search calls, including the last, without assuming an FP implementation of a local optimum oracle. Taking A nonempty retains at most one base call. This extends L3b, where even a single additional search verifier consulting an arbitrary earlier choice need not be an open test in the original language.

## Choices and clocks

A choice function for a relation B assigns a legal answer to every query x, consistently on repeats. Each component in A includes a fixed polynomial answer length bound. Pack the finite family into one tagged relation, with a fixed default answer on unused tags. If A is empty omit this stage.

At each later stage fix an instance parameter x, a feasibility test F(x,s) including |s| ≤ p(|x|), an initial feasible string i(x), a binary natural value v(x,s), and a move N(x,s). All four computations may ask earlier choices polynomially many adaptive questions. For **every** coherent earlier choice and every x,s, a move on a feasible string preserves feasibility and either fixes the string or strictly increases its value. The legal answer test is

    B(x,s) = F(x,s) ∧ N(x,s) = s.

The answer function at this stage can be any total choice for B relative to the earlier functions. Choices are shared throughout, including inside all later checks. The rules exclude circular dependence. Every standard partial tower extends by finite maximization at each instance and then choosing a least optimum in shortlex order.

At every stage include symbols for all deterministic polynomially clocked computations querying the choices so far. Clock query and answer lengths, as well as ordinary work, by fixed polynomials in joint input lengths. A computation with a bound on legal histories can be truncated at that bound with a default elsewhere. Fixed-size term compositions are allowed. Use distinct machine symbols if needed. The lower languages embed in the later ones. Bounded quantifiers have the L3 polynomial bit bounds.

## Proof

1 ⇒ 4 follows because ∀e W₂(e,R(e)) is a shared true universal sentence. Statement 2 implies 1 by ignoring H. Statements 2 and 3 are equivalent by L3a and L3b. The substantive step is 4 ⇒ 3.

Suppose 3 fails. By completeness take M satisfying U + Tot(A) and C₂(c) for some internal c, where C₂(c) says ∀y ¬W₂(c,y). By L3, M satisfies bounded induction. Expand M, retaining its domain, c and all prior interpretations. At each stage maintain both properties below.

* All shared true universal sentences and bounded induction in the current language hold.
* Every current function symbol is interpreted by an original FP term with c as an extra parameter. This means equality of functions **in this model**.

They hold before any choices are added. Assume them for the lower language and add one choice for B.

**Totality in the lower model.** For the base family use Tot(A). For a local search stage, the assertions about i, N and v are shared true universal sentences in the lower language. Let K(x) be a bound on the numerical value at feasible strings, for instance an all-ones word of a sufficiently large polynomial bit length, converted to the L3 rank convention. Its bound is shared universal as well. The bounded predicate

    P(t,x) = ∃s [|s| ≤ p(|x|) ∧ F(x,s) ∧ v(x,s) ≥ t]

holds at zero. If there is no feasible fixed point, moving a witness proves P(t+1,x) whenever P(t,x). Bounded induction gives P(K(x)+1,x), contradicting the bound. This argument uses induction in the language **already** constructed.

**Choosing inside the model.** Replace lower symbols of B by their original FP terms with parameter c. The result is an open bounded search test. L3's extraction term, applied to the existential with that matrix, supplies a single original FP term b(c,x) with M satisfying ∀x B(x,b(c,x)). Clip the term to B's answer length on arbitrary standard arguments, returning an empty word when oversized. The clipping leaves its interpretation unchanged at c. Interpret the new choice by b(c,·). Interpret every new machine by the lower-language computation replacing that choice by b(z,·), with z set to c. This is a lower-language FP oracle computation in the joint inputs, so the second invariant persists by substitution.

**Universal truth in the expanded language.** Let ∀w φ(w) be any shared new universal sentence with φ open. For a variable z simulate all terms of φ using b(z,·) for the new choice. Denote the resulting lower test by φ*(z,w). Record every new-choice query used during these computations. A lower-language polynomial oracle computation d(z,w) returns the first such x failing B(x,b(z,x)), or a default if none fails. B tests use only lower choices.

For every standard coherent lower choice and all standard z,w,

    ¬φ*(z,w) → ¬B(d(z,w), b(z,d(z,w))).

Indeed, if every logged query passes, identical queries receive identical answers. This finite partial function extends to a legal total new choice with those answers, using standard totality elsewhere. The evaluations are then unchanged, contradicting falsity of φ. This argument does not require b(z,·) to be globally legal on standard z. The displayed implication is shared universal **in the lower language**, so it holds in the lower model. Substitute c for z. Total validity of b(c,·) makes the consequent impossible. Thus φ holds in the expansion. The first bad query removes any need to extend a nonstandard transcript externally.

**Induction in the expansion.** Translate each fixed bounded formula by substituting the original FP terms with c. Polynomial bounds remain polynomial in all the parameters including c. Use L3 in M with parameter c. This restores the first invariant and completes the induction on the fixed list.

The final expansion satisfies U(A,H) + I(A,H) + C₂(c), refuting 4. This proves the equivalence. The same proof permits a later open bounded answer relation whose totality follows from the preceding shared universal theory plus bounded induction. The explicit local search argument above verifies a family meeting that condition.

## Audit, stakes and costs

For A empty, NoRef₂ excludes the proof of L₂ in the expanded theory by 1–4 and L1. For any A, standard P ≠ NP separately excludes a proof of ¬L₂ by L2 and the existence of standard coherent choices. NoRef₂ is still open. Eliminating the sole arbitrary base call, allowing input-dependent tower depth, or imposing a canonical optimum rule with a universal optimality check remains outside this proof.

| Resource | Bound and provenance | Check |
|---|---|---|
| Native state count, deadline | m = q+1+36q(⌈log₂(q+2)⌉+12), (n+2)² transitions inclusive | M0 |
| Formula and witness | n bits, at most n assignment bits, pair ≤ 3n+1 bits | v1 |
| Advice and schedule | fixed descriptions before e, no guessed bits, arbitrary legal choices quantified universally | L |
| Preprocessing, movement, checking | if evaluating φ uses at most T steps and queries of length ≤ T, testing the log costs at most T times a polynomial in T+|z|+1, with lower calls charged as oracle calls | L |
| Storage and resets | storing query strings uses at most T²+O(T) bits with prefixes, fresh checker space polynomial per call | L |
| Whole computation | fixed finite composition of polynomial bounds, including L3 encoding and extraction. No native recovery or 2^s(n+t) estimate | L |
| Aggregate | one base answer at most after L3b, zero for empty A. No bound uniform in the tower description or in the length of a proof | L |

**Published comparisons.** [Buss, §3.3.3, pp. 133–134](https://www2.karlin.mff.cuni.cz/~krajicek/Buss-Handb2.pdf#page=55) gives the local search definition and the Buss–Krajíček totality theorem. [Buss and Johnson, Theorem 6.1 and Corollary 6.2](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/NPSearch/NPSearch.pdf#page=31) compare Turing and many-one reductions to ITER and other problems. We prove the needed totality here. The extra step for W₂ is elimination of all local search calls even with earlier shared choices. We claim no priority. For completeness and the v1 extraction terms see [L1 and L3](logic.md).

**Reproduction.** From the repository root, Python 3 with assertions enabled, run the following baseline control. It should print baseline OK. This checks the v1 finite fixtures only. The mathematical proof needs independent review.

    python3 -B -c "import json,subprocess,sys; p='atg/baseline/Track_A/'; assert json.loads(subprocess.check_output([sys.executable,'-B',p+'checks.py']))==json.load(open(p+'expected.json')); print('baseline OK')"

**Review checklist.** Test lower-choice dependence in the move computation, repeated queries across distinct terms, validity of the first bad query implication at arbitrary standard z, substitution at nonstandard c, and bounded induction after translation. Reject any inference from standard totality alone to internal totality.

**Next test.** Can one add a requirement to return a *global* maximum of a polynomially bounded feasibility problem with binary values? Internal existence follows from bounded induction. The current proof breaks when the log checker must certify absence of better feasible strings. A one-bit objective already lets the choice report whether a given bounded open predicate has a witness. This distinguishes global optimality from the local fixed-point test used here.
