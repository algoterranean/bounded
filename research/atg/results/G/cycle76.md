# G76 · Joint evaluation for sparse changes to an arbitrary SAT word

G, Cycle 76. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [X75](../X/cycle75.md), [G74](cycle74.md), [PI-83](../../proofs/collection61.md), [G62](cycle62.md), [A57b](../A/cycle57.md), [L71](../L/cycle71.md). No complexity separation. These statements concern the internal ordered SAT decision device at one length. The ordinary native search sentence has different quantifiers.

## G76a · X75a,b audit

The joint-product and batch proof passes, with X75a's bookkeeping on decisions adopted. In G74a one may explicitly guess the current decision vector before constructing target polynomials. For each fixed prefix of J stages this costs at most 2^J in G74 and 2^(JT) for batch size T. The actual installer never chooses decisions by guessing. They must always be correct on the words it installs. Previous exposed gate vectors are synthesized by truncated evaluation on the installed prefix. For the upper estimate fix all check digits, so each earlier systematic adder wire is a function of one block when enabled, and a fixed default when disabled. Raw fields remain visible. At no point may the current comparison use its own decoder outputs as inputs to the target. It compares the externally determined request to the decoded record.

On each true prefix all T canonical SAT witness outputs can be checked simultaneously by T instances of the single-prefix argument, at inverse-polynomial failure budget each. The product degree is O((T√n+S+1)polylog n), with S charging auxiliary unique evaluations. The number of tested earlier full vectors incurs no analogous degree term because they are shallow on earlier single-block functions and raw data after fixing the check digits. There are only J successive stages. Taking a product of t labels or target coordinates adds td for shallow degree d, while one shared transcript polynomial suffices. Distinct guessed histories cannot survive their first false reply. The grouped reductions in G74a decrease the finite score on every summand, including those multiplying nonpivot majorities first. The lower estimate is separate and uses the unfixed check matrix.

For the [X75b](../X/cycle75.md) quantities A=g u²/(n³T³), L=Θ(nT), K=ceil(√(ngT)/u), the unrounded values give

    nTK = g/√A,     nT/√K = u/A^(1/4).

Rounding is harmless since K≥n^(ε/2). The tensor check construction uses constant order h with L^(1/h)≤K, possible since L=O(n²). For arbitrary fixed J the stage count, masks, binary arithmetic, comparison and even quadratic priority gates fit o(g). With b_i=ceil(A^(i/(32(J+1)))) and S=u we have D≤u A^o(1) by the second hypothesis. Each t_i loss multiplied by log n is o(u) since b_i/b_(i−1) dominates fixed log powers and D/u≤A^o(1). The last binary loss is o(u) by A≤n^(3/2) and B=n^(1/4−o(1)). The trit near-tie loss and the logarithmic conditional loss are respectively O_J(u A^(−7/32)) and O_J(u A^(−1/4)polylog n). The decision union is negligible by T/u≤A^o(1)/√n. The same calculation for G74b with K=ceil(n√H) requires D≤√n H^o(1), which holds for the declared S and actual degree. The likelihood bound of A57b covers the monitor cutoff exp(−L log³ n) after raising the amplification factor. Normalized earlier auxiliary instances consume O_J(u log n) bits, no more than O_J(L log n), and earlier true outputs stay fixed on these cells. Discrepancy guards require only earlier indices or the PI-77 hitting tuples. No assumption of independence of later edits is needed. These checks verify the claims for the stated ranges.

At g=n², u=ceil(√n)log^C n and T=1 for fixed C, the explicit A is only O(log^(2C) n). The depth and size constants of theory terms are unrestricted over finite fragments. In particular b_i/b_(i−1) from the displayed prescription need not dominate the shallow degree d. Even with fixed d at a chosen positive log power, increasing J makes that prescribed ratio too small. The available argument applies to superpolylogarithmic slack and leaves fixed logarithmic slack open. This is a limitation of the estimates, not a general impossibility.

## G76b · A different batch grant at the exact n² gate cap

**Proposed extension.** Put u=ceil(√n W), where W dominates every fixed log power and u≤m≤n. Assume the dimension conventions of PI-83. In the same model conclusion as X75b with T=1, including Eval through u, add the following grant. Fix T′=o(u), 1≤T′≤n and q≥1 such that T′ q log n=o(n). For every represented base word of n bits and every represented T′ by q rectangle of bit positions with inactivity tags, the represented SAT device has a simultaneous rectangle of its **complete gate vectors** on the T′ words obtained by toggling each row's specified bits. Repetitions cancel in pairs. Words may be malformed. No simultaneous rectangle of satisfying assignments is required by this extra grant. Every individual positive still has a verifying witness. Yet a represented m-row list can have no represented submission of u correct distinct decision bits. The increasing-error variant survives. Negation would force such a submission in every model satisfying these grants or exhibit a proof of the negation of the standard implication.

For example, use T′=ceil(√n), q=floor(√n/log² n) with any superpolylogarithmic W such as 2^ceil(√log₂ n). This grants polynomially many full vectors at the exact quadratic cap, even when X75b's unrestricted T bound is subpolynomial. The positions must be supplied. No shallow conversion from arbitrary nearby strings to their edit lists is presupposed.

**Physical realization.** Use a fresh stage per ground invocation, including scalar ones. All stages share the same type. Store the base word, tags, binary edit positions, scalar or batch mode and one decision per active word. The trit width L=Θ(n) suffices. Encode scalar requests in the first row, with zero edits and other rows inactive. For comparison to the actual input bit j compute each reconstructed bit by the XOR of the decoded base bit and the active equalities to j. Binary position comparisons and their internal gates cost O(log n) each. A binary XOR tree computes the parity of these flags for each bit. Every internal XOR wire is itself parity on a fixed subset, hence shallow in the parity language. Parallel equality trees and priority selection take O(nT′+(T′)²) gates. All additional wires cost O(nT′q log n+nT′+(T′)²)=o(n²). Choose K as in X75b for T=1. Thus slot decoding, raw constants, masks, reconstruction and all other gates together fit the quadratic cap for each fixed fragment. Disable arithmetic before decoding after an earlier hit, as before. A repeated word always selects the same first match. Later edits cannot alter the earlier trajectory except for exposed raw fields.

**Accounting.** Install the normalized base, edit data, tags and correct T′ decisions in a single edit. In the conditional estimate the lower monitor preserves the compressed arguments themselves, plus scalar query and auxiliary evaluation arguments, using O_J(n log n) bits. Their equality forces the same expanded words and decisions. The earlier gate arrays are reconstructed on the truncated prefix with earlier arithmetic fixed conditional on enable. New parity trees satisfy exactly the same shallow condition. Full output rectangles have polynomial width and need never be frozen individually.

In the joint upper estimate guess those T′ decision bits per batch at cost ≤2^(JT′). A batch operation returns only complete circuit vectors. Given the earlier decoded single-block functions and decision guesses, every wire of the new comparisons is shallow by the preceding argument. Scalar witness operations still use G74's canonical certificate and can refer to words already installed at earlier batches. There are only J such scalar invocations, including nested terms and ground instances of individual correctness. Thus D=O_J((√n+u+1)polylog n), with **no T′ factor**. Use X75b's T=1 bounds with A=u²/n and the additional JT′=o(u) guessed bits. All logarithmic losses are o(u).

At every ground row index of a batch include the agreement test against its individually evaluated word. A single word witness function gives the accepting direction whenever needed. Even if an index term depends on later responses, it selects an entry of the already installed whole rectangle. Every represented gate value is uniquely determined, and every ground verifying pair forces acceptance by the true decisions on installed words. The discrepancy and hull steps of X75b apply. No scheme with the batch symbol is included. The standard implication remains true by ordinary concatenation. This proves the stated local independence with the enlarged antecedent.

**Next test.** Joint SAT assignments on these batch words would require a separate improvement. Charging T′ independent witness certificates in D loses the estimate. A second open test is a new near-tie or installation proof at fixed log slack.

**Control.** Run python3 -B verify.py --lean from atg for the inherited tests. The Python snippet below checks parity expansion against sequential application including inactive and repeated edits. Expected output is G76 9548. It does not verify the asymptotic proof.

```python
from itertools import product
count=0
for n in range(1,6):
    for base in range(1<<n):
        for edits in product(range(-1,n), repeat=3):
            result=base
            for pos in edits:
                if pos>=0:
                    result ^= 1<<pos
            assert result==sum((((base>>j)&1)^(edits.count(j)&1))<<j
                               for j in range(n))
            count+=1
print("G76",count)
```
