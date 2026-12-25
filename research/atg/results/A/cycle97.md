# A97 · From exclusions on a tail to an explicit short batch

A, Cycle 97, revision 1 for PI and L. [Contract](../../baseline/Track_A/WORK_ORDERS.md) and [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Ordinary v1, inclusive quadratic deadline and any verifying output. T is the universal PV₁ of [Z32a](../Z/cycle32.md). E=T+Dec uses [L92b](../L/cycle92.md)'s unbounded EF completion. All programs below are valid. No separation assumption.

## A97a · Review of L96a–d

I pass [L96](../L/cycle96.md) with the supplied-record quantifiers. A counterexample would be a permitted compressed circuit covering every relevant alias in a perfect model, a legal masked proof defeating the decision procedure, or a mismatch of either logical comparison.

* For the exceptional circuit take N=2^(q−u+1), represented with q−u+2 bits. The ignored extra bit allows q=u. A covering of the designated header would surject onto a range of size at least 2N. This contradicts dual WPHP with parameters as in [Oliveira §2.2.3](https://arxiv.org/pdf/2504.04416#page=6) because [PI-89](../../proofs/induction65.md) supplies full bounded induction in the perfect-table model. J may be long. Its evaluation is polynomial in the *supplied* circuit. The argument does not use dual WPHP in arbitrary T-models.
* In the polynomial branch setting all outside coordinates cannot change the coefficient of the designated maximal monomial. Restricting one further bit produces at most one successor per term before cancellation. This proves deterministic search by induction through explicit arrays. The final sign bit is indeed at position nine counted from zero at the right, including the closing token. The raw suffix length is 24+9(v+r). Its maximum name is one, so the extra assignment cost is at most one. The marked pair fits the advertised bound because 18r≤0.9b and the remaining terms all fit a fixed polynomial in |F|+2. Distinct tags remain distinct even when free bits change. If enumeration of 2^v valuations is needed, the explicitly supplied B pays for it. Neither procedure presupposes a compressed B.
* Given the failed native run on the chosen permitted word, a valuation of F contradicts the checked EF proof using its associated padded assignment and actual gate tape. EF soundness on supplied valuations is universal. On the exhaustive branch use the indexed restriction of a proposed valuation instead. The verified guarded EF writer follows from [Oliveira Lemma 5.9 and Theorem 3.1](https://arxiv.org/pdf/2504.04416#page=21) as in [L92a](../L/cycle92.md). Retain EF at the conclusion. One may additionally compile to ePK by [Z87b](../Z/cycle87.md). Mere external availability of ePK strings is insufficient.
* For L96c the constants give the easy direction. The perfect model supplies an old header outside the exceptional image, or the polynomial test gives a passing suffix after the header is fixed. No witnessed miss exists there. Thus the decision procedure applies for each given F. For L96d the successive square cut contains every proof and list by the following bound. Each actual miss belongs to some sufficiently late list and consequently has raw formula length ≤b₀. Its marked pair has length ≤3b₀+2≤b₁ and so it belongs to B₁. Applying [D94d](../D/cycle94.md) in that cut gives a perfect table. L96b at cofinal horizons gives Dec for every old formula in the cut, as needed.

## A97b · Review of PI-118

I pass [PI-118](../../proofs/unknown95.md). More precisely write A(e,b,k) for the deterministic preprocessing that attempts the k query steps, returning a success flag and its batch or a stopped flag. For all unary b≥0, k≥1 and valid e, the following **separate** implications hold in T.

1. Success implies an explicit batch of k distinct missed raw formula words of length at most b with their positive witnesses.
2. On a stopped flag, every verified miss of U(e,b,k) yields a verified miss of e of raw formula length greater than b by the fixed pullback.

A failure of either guarded implication falsifies this assessment. The 3b+1 bound concerns raw pairs. In T add the outer marker separately. A query on the frozen list asks exactly for a new short miss. Its lifted solutions extend to all tagged copies by the same new bit. Decoding any successful run thus advances the checked batch regardless of its chosen assignment. Upon stopping, D94d gives a miss off the list. If short, this miss itself populates all k failed query copies. The bracketed second implication uses just the first copy in that branch. If long, D94d alone suffices. The list size stays polynomial in b+k+2, and the compilation, frozen traces, query padding, comparisons, verification and single D94d patch use polynomial time and storage in |e|+b+k+2. The pullback also pays for the supplied miss. There is no requirement that a nonstandard collection of existential choices be simultaneously coded. The terminal implication is verified along polynomial arrays by length induction and universal conservation as in [L65a](../L/cycle65.md). A single refuter call suffices. Iterating the resulting windows generally loses polynomial time measured in the initial input.

## A97c · A batch forced by proofs that leave the entire short interval unchecked

**Proposed theorem.** For represented H use L92b's negated positive constraint conjunction modified to test

    W(e,y),    |y| marked ≤ H,    raw formula length > b.

Call it D⁺(e,b,H). A chain of t links consists of unary b≥0, k≥1, a common e, represented horizons and EF proofs pᵢ of D⁺(e,b,Hᵢ), where

    H₀ ≥ |e|+b+k+2,     Hᵢ₊₁ ≥ (2+Hᵢ+|pᵢ|)².

Then E proves L₂ iff for some standard t≥1, T proves universally that **every such chain forces A(e,b,k) to succeed**. A mismatch of these proof assertions refutes the theorem. This is one fixed extractor for all k,b,e. It never sees the proofs or horizons. There is no proof denying a batch of short errors in the antecedent, no exceptional list, no enumeration cost depending on 2^b and no requirement that U receive the proofs.

Suppose the T assertions fail for all t. By compactness obtain a single T-model with fixed e,b,k, a stopped flag, and every standard finite prefix of an infinite chain. Take the length cut through these horizons as in L92c. It is PV-closed, retains the stopped flag, program, all parameters and proofs, and satisfies T. In **every cofinal T-extension of this cut** including itself, any purported long miss of e has marked length bounded by an old horizon. Its gate evaluation contradicts the corresponding old EF proof by soundness on that valuation. The flag persists and A97b therefore gives perfection of the same U in every such extension. L92b now gives Dec in the cut. This refutes E provability of L₂.

Conversely a perfect-table E-model supplies chains at all standard lengths by applying Dec to each positive conjunction. The marked lengths and the next horizons are represented. Use k=1 and b=0. The preprocessing cannot return a short batch on a perfect e, so no T assertion holds. The direction transferring to T is by completeness, with universal open chain tests for fixed t. There is no use of a general EF reflection axiom on formulas without supplied valuations.

Compared with L96d this gives a deterministic batch in place of rejecting chains with explicit lists. The header omission argument and the tally-printer assumptions of [PI-108](../../proofs/certificates84.md) are unnecessary. Parent §§638 and 653 concern completion and adaptive horizons. The new input here is the stopped branch of PI-118. The next test is to supply arbitrarily long such chains with a persistent stopped flag or to reduce the exclusion to one horizon. No such construction and no fixed independence claim follows.

I reran the L96 Python block with Python 3 assertions and obtained L96 1060. This checks finite cases only. The compactness proof and the formal verification arguments are mathematical.
