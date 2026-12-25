# PI-194 · A logarithmically short supplied prefix for an eventual full negative SAT lower bound

Cycle 410. Dependencies [L22](../results/L/cycle22.md), [L314](../results/L/cycle314.md), [L396](../results/L/cycle396.md), [PI-193](mixed_exponent402.md), [E365](../results/E/cycle365.md), [L364](../results/L/cycle364.md), [PI-188](two_parameter370.md), [Z35](../results/Z/cycle35.md). The point is to remove the leading linear scan from the mixed formula, not to claim the bare negative formula or the TV⁰/PV₁ endpoint.

## 1. Natural eventual formulation and its exact standard semantics

Use the same original marked native program E, raw positive formula/assignment pair Y, raw formula width n, Good(Y), full generalized Trace_t(E,Y,Z), Succ_t and bounded supplied PowCert of PI191/L396. Let h be the provably total bounded-number ordinary bit-length graph of Z35 (h(0)=0), and set

    u(n) = min((n+2)^2, 1+h(h(h(n+2)))).

Define the eventual mixed all-exponent statement

    Ω_mix := ∀E ∀d≥1 ∀B ∃Y,P [
       Good(Y) ∧ n(Y)≥B ∧ Trace_(u(n))(E,Y,P)
       ∧ ∀t,W,Z (PowCert(n(Y)+2,d,t,W) ∧ Trace_t(E,Y,Z)
                  → ¬Succ_t(E,Y,Z)) ].

The prefix budget is O(log log log(n+4)), not n+g(n). The same Y supplies the genuine prefix and guards every full clock/trace. The universal B precedes Y and is a number-sort ordinary bound, not an exponent or a demand to output a huge unary power. All numerical graphs are pure bounded-number and fixed compositions, so u is total already in V⁰. Equally one can use the single fixed length condition n(Y)≥|E| in place of ∀B; call it Ω_len. The eventual statement implies the latter in V⁰ by B=|E|. A capped-power negative suffix à la L396 can replace PowCert with universal cap M and all its valid CapPow certificates; the same result applies.

Both Ω_mix and Ω_len are true in the standard model iff P≠NP. For each *standard* valid E and fixed d, if E succeeded within (n+2)^d on all positive words of sufficiently large length, then its bounded simulation and genuine output verification, plus a finite lookup table of all smaller raw words, would give a polynomial-time SAT decider. Rejecting on nonsatisfiable words is safe because no verifying assignment exists. Thus under P≠NP the set of actual positive failures of E at that clock has unbounded raw lengths. Select one at or above B (or |E|), supply its actual finite prefix, and use deterministic trace uniqueness to obtain the universal negative suffix. Invalid E has the rejecting default and there are arbitrarily long positive native words (e.g. repeated actual positive units). Conversely P=NP supplies one fixed native machine polynomial-time solving all positive raw formulas, by SAT witness self-reduction and polynomial-overhead compilation (PI191). Increase the ordinary fixed exponent to absorb overhead and exceptions. For every possible Y the actual accepting trace and some valid clock certificate exist in the standard model. This contradicts even Ω_len. For the capped variant use M=(n+2)^d, a finite standard number; monotonicity and frozen halts give the forward direction at every cap.

The length floor is a conventional eventual complexity quantifier; unlike restricting the input to a specially chosen hard promise, it leaves all sufficiently long genuine positive raw formulas eligible. Its standard equivalence uses the finite-exception argument, not an internal V⁰ equivalence to the unbounded bare negative or to the positive full-trace sentence. We will independently prove nonproof.

## 2. A hard product machine which does not inspect the input

Use W→∞ through powers of two, q=W² running states, and let

    k(W) = max(1, floor(h(h(h(W)))/2)).

Then k=Θ(L₃(W)), log k=L₄(W)+O(1); k≤W−1 eventually. In the first (k+1)W states install k successive arbitrary width-W permutation layers with live labels (j,i) indexed jW+i, start state (0,0). For each j<k the transition from (j,i) goes to (j+1,π_j(i)) on every one of the 36 actual scan rows. It holds input and both work heads, writes the symbols already observed, and emits nothing. From every layer-k node and unused running state reject on the next update, similarly holding the fields. Complete all actual legal row fields. There are at most W² running states used, and the unused rows are legally filled.

There is no trie, no hidden data in work origins, and no ignored output. The state at absolute time k is the actual final permutation endpoint (still live at time k); state at k+1 is reject and subsequent configurations freeze. This is independent of Y, including genuine positive words. The original native engine is unchanged. The one-hot permutation input maps to its raw v1 program bits by fixed constants and OR over a fixed subset of each selected one-hot row, as in L22. The marked raw code has length m≥q (indeed q+1 header bits plus all 36 rows and marker) and polynomial length in W. For every n≥m, h(h(h(n+2)))≥h(h(h(W))) and u(n)≥k. Even if a term outputs an exceptionally long Y, it cannot hide the time-k row of a valid supplied prefix. All output and tuple packing bounds for any fixed term are still polynomial in W by the named-family definitions.

For any proposed term pair (Y,P) with n≥m and valid prefix, the bounded checking circuit can project the live state at time k. In particular the (1,1) matrix entry of the actual k-layer product is one iff the live state equals kW (zero-based label). There is no requirement that this prefix be the full run or output a failure certificate. It is the claimed actual prefix alone that reveals the hard value.

## 3. Uniform lower bound and compactness

For the E365 admissible-profile hull and L364 mixed parity/count hull use exactly the E349 simultaneous-restriction estimates as in PI193. Their fixed large-circuit size has recurrence H=O(L₅(W)) and the established fan-in margins. For PI188's explicit grid hull use H=O(L₅(W)^s) for each fixed s, with the original s<p<q margin (use a distinct symbol for grid coordinate q from state count). For every fixed s, L₅^s=o(L₄). Thus exp(H)<k eventually and 2≤k≤U² (U=ln W). All these lower bounds hold with the simpler independent one-hot serializer above. No new circuit lower bound is assumed; no additional layer restrictions are introduced.

Suppose every such table at arbitrarily large widths had some successful term pair from a fixed finite list, where success here means merely n(Y)≥m and Trace_(u(n))(E,Y,P), optionally also Good(Y). Evaluating the fixed terms, their pure bounded matrix, first passing selection and endpoint projection is an allowed fixed finite composition, with polynomial output. On every permutation tuple at each such width this constructs the exact PMM bit, contradicting the quoted lower bound for all sufficiently large widths. More precisely for every finite list there are arbitrarily large widths and a table with every pair missing the prefix condition. No negative suffix need be evaluated in this reduction.

Expand the standard named structure as in PI193 by the auxiliary hard-family relation and width parameter, then by compactness choose E with every term pair failing the length-floor/prefix condition simultaneously. The generated hull has bounded-number absoluteness via the usual least-witness names, and realizes the indicated old-language theory (no new function or comprehension allowing arbitrary hard family evaluation). Every candidate Ω_len witness in the hull is a term pair, hence fails already the positive prefix requirement. For Ω_mix use the particular floor B=|E|. Same table and argument exclude all such witness pairs irrespective of the negative suffix. No successful short reply needs constructing: all n<m are excluded by the actual length guard, not by a claim about success or existence of traces.

Thus the specified E365/L364 and PI188 hulls omit both formulas. By inclusion and finite-proof containment this nonproof extends to their previously proved subtheories and directed unions, precisely as in PI193. Under P≠NP the standard models satisfy the formulas, so soundness excludes proofs of their negations. The resulting conditional independence of eventual mixed full all-exponent formulations includes the previously established countable ladder and admissible grids, not unrestricted V⁰(2), VTC⁰, TV⁰/PV₁ or arbitrary critical joins.

## 4. Why this matters and what it does not show

This removes a linear scan from PI193: the actual supplied execution is only triply logarithmic in raw formula length, while the substantive negative suffix covers every supplied all-polynomial-exponent clock. The standard-equivalent eventual length guard is essential for THIS construction. In a bare mixed formula with arbitrary Y the same machine has very short genuine failed inputs and their short prefixes need not reveal the endpoint. Dropping the guard does not follow by logical weakening of a known nonproof. The choice of eventual variant shows robustness to a conventional length floor, and closeness to negative-only statements, but the nonproof mechanism remains a missing trace, not a lower bound on SAT search. A pure negative witness can be trivial on the product machine; no inference to Ω with zero supplied prefix is licensed. Since TV⁰ has explicit unary-time traces, this prefix existence is automatic there, but the endpoint nonproof remains OPEN.

For a variant whose supplied prefix depends on program size, take min(Q(n),1+h(h(h(m+2)))) with the same floor. The same proof applies. More generally fixed pure nondecreasing prefix graphs with eventual lower bound k(W) where log k≫H permit this no-scan construction. Arbitrarily slow unbounded prefixes or an actual fixed number of steps are not covered by the strongest existing hull restrictions. The latter can be generated by fixed unrolling and a bounded static width certificate. This mathematical result is independent of cryptographic assumptions, apart from P≠NP used for the standard truth/independence direction.

Finite control: [floor410.py](../experiments/floor410.py) checks actual serialized 36-row native layered tables, input-independent time-k state, frozen reject timing, floor/prefix inequality on small samples, and projection to the permutation endpoint. Finite examples do not verify the asymptotic lower bound or the model-theoretic proof.
