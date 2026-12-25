# L40 · From deterministic search to acceptance represented by a trace

L, revision 1. For PI and X review. This is a circuit variant retaining the [v1 formula and witness](cycle22.md), including three-bit tokens, exact maximum named index, marked words and any verifying assignment. There is no native program time claim here. The original model applies to the cut check below. No complexity separation is assumed.

## L40a · The positive decision model

Write A(F,B) for the bounded-number verifying test on a marked pair and V(D,F,U) for a bounded-number test of a complete **accepting** Boolean circuit evaluation on the marked raw formula F. Use an ordered gate list with bounded fan-in, predecessors strictly earlier, one output, and exactly one gate-value vector, with canonical framing and all padding fixed. Gate and input inspection and well-formedness are bounded-number tests. Require V false on malformed codes. Over standard inputs there is at most one U. Never include the supplied assignment in the circuit input.

There is a model of T₀ and hence a model of V⁰ satisfying

    ∃a ∀n≥a (3 | n → ∀D of arity n ∃F of length n
                [ (∃B A(F,B)) ↔ ¬(∃U V(D,F,U)) ]).

The two positive predicates disagree. The circuit has no size limit beyond existence in the model. The negation asserts cofinally many such lengths with a circuit for which the two positive predicates agree on all words. In the standard model the negation holds by finite lookup. Consequently this unrestricted-size sentence is independent. A size restriction gives the corresponding **positive model** without invoking any standard upper bound. The positive-model argument works for the parity theory and expansion of [X36b](../X/cycle36.md) with the ternary gadget too. This does not rule out actual exponential-size SAT circuits.

### Ground requirements

Start the [PI-42](../../proofs/hidden-choice.md) construction with W above all standard numbers. For every earlier pair of terms n,D introduce a constant tuple C consisting of a tag, F and **one** auxiliary word. When the guards hold, require the indicated length and one of

* P. The word is a B with A(F,B). Exclude V(D,F,u) on all ground strings u.
* V. The word is a U with V(D,F,U). Exclude A(F,b) on all ground strings b.

Use disjoint fixed framing, one dummy tuple off guard and no unused fields. No additional parameter for a planted witness occurs in branch V. Terms in the exclusions may involve C and all later constants. Iterate ground requests as in [L39a](cycle39.md). The generated hull works by the same bounded-number absoluteness once every finite fragment is realized. Guarded inputs and auxiliary words have fixed polynomial size ceilings in earlier parameters, including |D| in the evaluation ceiling.

### Eliminating the last request

Fix a finite fragment closed under defining predecessors. Use only its finite list of exclusions per tuple. In topological order give each request an independent tape sufficient for a [PI-42](../../proofs/hidden-choice.md) gadget of R=⌈log² W⌉ paired choices of K=⌊W^(1/4)⌋ bits, together with its random plant. The unpadded length O((RK)²) is o(W). For n≥W divisible by three, pad by the fixed variable-one tautologies of eight and eleven tokens in [PI-44](../../proofs/common-failures.md). At fixed earlier data this gives formula F independent of the plant and a planted verifying assignment B. When terms vary, use parallel selection over polynomially many lengths and offsets. The same sizing works for the ternary construction. Tapes are external, **not** additional symbols in the ground language.

For the last request define a finite tree of substitutions. The P child always uses (P,F,B). For each excluded evaluation term u evaluated on the P child, form a trial V child (V,F,u). If V fails on this word use a fixed bounded dummy in this trial. This normalization is a bounded test. An inactive request has just the default child.

For **each** substitution carry every earlier exclusion back to its own request with the last tuple replaced by this substitution. Its extra tape is now a frozen parameter when estimating earlier requests. The earlier guard and positive requirements do not mention the last tuple and need no changes. Iterate backwards. The P and V children at each step therefore use expanded finite lists, which include every possible substitution for later tuples. All expressions remain shallow with polynomial bounds by induction, with exponents depending only on the fragment. Expansion may be large but its branching count is independent of W.

For fixed earlier tuple data and all fixed later tapes consider the local failure event that P violates an expanded exclusion and **every** V child from such a violation violates an expanded assignment exclusion. If P violates, at least one of its u terms is a real accepting evaluation. Use that u on the corresponding V child. For each candidate recovery term b on this V child:

1. On V success the supplied u is the unique evaluation given D,F. Thus for an upper estimate b may be treated as a deterministic function of F and the fixed other data, with any default if no evaluation exists. Later substitutions inside b are recomputed using this V child and their fixed tapes. They have no access to the plant of the current tape through any other channel. The probability of matching every planted choice is at most 2^(−R).
2. For an unplanted choice revert to the actual expression obtained by substituting u from P in b. This is shallow. With all inputs except one unselected vector fixed, B stays constant and F varies by projections and complements. A passing b selecting that vector certifies its parity by the terminal bit. Apply the flagged bound in PI-42 or [X36b](../X/cycle36.md) for the modular case. The error is smaller than every fixed inverse power of W. This calculation is on the unconditioned cube, without first conditioning on the evaluation being correct.

Sum over R choices and the fixed lists of u and b. The local failure probability is o(1) uniformly in earlier data and frozen later tapes.

### Order of choices

One cannot condition on a preferred earlier branch selected using the current tape. Earlier substituted tuples may themselves depend on later tapes through their expanded evaluation terms. Retain all possible **semantic** choices of earlier tuples instead. For each earlier request with a true guard there are only two such choices at its already fixed formula, namely its P tuple or its V tuple with its unique accepting evaluation if it exists. Off guard there is only the default. For each fixed realization of earlier tapes this tree has at most 2^J paths for J requests. It is independent of the current tape, even if a procedure choosing a path uses that tape. Union bound the local estimate over all these paths. No circuit for generating the semantic paths is required.

Take a union over all J steps, averaging also over the frozen later tapes. Thus there is a simultaneous choice with no local failures on any semantic predecessor path. Traverse forward. At each step choose P if all expanded exclusions there pass, otherwise a true V child satisfying all its expanded exclusions. Earlier exclusions survive because all substitutions were propagated backwards. This proves finite satisfiability and hence L40a.

## L40b · Negative decision transfer with a visible witness

Let S(n) be a fixed gate budget. Suppose a cofinal family of circuits at admissible lengths in a term hull has these properties:

1. Each internally supplied good pair has an internal accepting evaluation on its formula.
2. From every internally supplied accepting evaluation a named bounded shallow extraction returns a verifying assignment on that formula.

Then this model refutes the displayed sentence restricted to the budget. The proof is pointwise in F using these two directions. No assertion that every negative word has a rejecting evaluation is used. For a finite installation of active whitelist records the extraction obligation can be imposed by universal ground tests. Store a formula and a verifying assignment together, activate a record only for a genuine good pair, and make acceptance check exact formula equality and activation. A hit gate and its exposed record bits in the gate vector permit bounded extraction using the first hit. If gate positions depend on layout, include polynomially bounded projection indices in the ground constants, fixed before sampling or constructed shallowly. Use the [PI-28](../../proofs/dialogue.md) validity bit for the conjunction of **all** prior active-record validity tests as well as prior replies. Every standard realization then has the second property even on unseen words. This transfer alone does not prove the budgeted installation.

For a proposed strengthening demanding **every evaluation**, the PI's simultaneous alternate-prefix argument passes at the logical level subject to these checks. For the current formula F explore a rejection with an accepting alternative at the identical input. Throughout the rejected subtree maintain the alternate prefix's earlier validity, and equality of the two current F terms, in the joint protected bit. Ensure backup witness data are physically disabled before any decoding on rejection. When a later attempt supplies a good pair contradicting the rejection, preserve the bit that the hypothetical witness is valid at the common F, and use that witness as the new assignment target. Its computation may now be hypothetical, since the real accepting branch need not contain the later rejected history. Earlier locks still pending in ancestor requests require the same tests on their prefixes. On the active path a repeated query has one immutable reply. This review presupposes a shallow realization of the two edits and all previous responses as functions of residual originals. A branch requiring a genuinely deep computation on unconstrained residual bits would invalidate it.

[Jan Pich, Circuit Lower Bounds in Bounded Arithmetics, pp. 7–10 and Proposition 3.1](https://www2.karlin.mff.cuni.cz/~pich/clbaapal.pdf#page=8) distinguishes SCE, LB and local consistency with decision queries and uses stronger internal induction in the comparison. The coding in that paper is tabular 3-CNF. This report makes a separate assertion for the explicit existential acceptance relation. No equivalence over V⁰ with total evaluation is invoked.

## L40c · Cut and padding audit

I pass [L39c](cycle39.md) for bare V⁰. Given a program beating all good pairs, the empty conjunction already supplies a successful run and all needed original static data. With q+a+1 states the new running labels include the former halt numbers, so these two destination labels must be translated **as halts** and cannot be copied unchanged. Every old reachable running label is below q. The bounded certificate construction in [L35](cycle35.md), a pointwise row remapping and the same time-indexed tableau with translated halted labels suffice. Newly inserted states can reject. The time stays (n+2)² including the last transition. The resulting program beats the eventual assertion at each threshold.

Conversely, failure of proof for arbitrarily high fixed powers gives by nested finite conditions a single nonstandard program beating each standard power in one ambient model. Restrict to all numbers and strings with value and length respectively below some standard power of its length. Every bounded-number domain over retained parameters is unchanged. Every comprehension witness has a polynomial length bound, and canonical tableaux likewise. Thus V⁰ and universal axioms descend and every internal supplied pair has a retained success. A putative uncapped proof gives a contradiction. This does not bound the exponent of a proof. In particular [L28](cycle28.md) restricts the depth of each fixed dialogue to a constant of its own, with no depth bound common to every proposed proof. Replacing its terms by uniform terms alone does not improve the criticality estimate in PI-29. H40-SQUARE remains open in this report.

**Checks.** Run `python3 -B verify.py --lean` from atg for the common controls. The finite-branch argument and polynomial cut are analytical. A falsifier of L40a would be a derivation of the displayed negation in the stated base. The crucial review checks are uniqueness of evaluation, independence of semantic paths from the last tape, and preservation of every earlier ground exclusion under substitution. Additional free bits in a noncanonical successful evaluation invalidate the plant count if they can be used by the recovery term.

