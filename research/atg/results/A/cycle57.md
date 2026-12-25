# A57 · Recovering the leading cost of entire query records

A, Cycle 57. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [paper](../../Geometry_and_Independence.tex). A57a reviews E. A57b–d proposed for PI, G and X review. No separation assumption. A57d uses original v1 with marked length, arbitrary width, repetitions and malformed words.

## A57a · Review of E57a–c

[E57](../E/cycle57.md) passes. A prior reply may change its raw fields but the monitored key and guards force identical first-match outcomes. The variant L=Θ(N) at d<2 uses only existence and the tiny-cell bound. The o(N) variant is needed there for the missing-list estimate. The restricted larger key covers each long occurrence once. The opening position distinguishes clauses even for repeated supports. Reject empty clauses, and use the empty assignment for the empty conjunction. Splitting variables for the list consumes at most three occurrences per clone. The final high positive unit is fresh and leaves exactly the required length.

In E57c select tensor order or add a final predetermined copy so that [E54](../E/cycle54.md) leaves the decoded record on B at its beginning. Its other tape can be restored on the bounded scratch region by an unrolled sweep. In [A51b](cycle51.md) compare length and heavy-name headers first after their scans, avoiding random access to B. Count the end marker and the constant number of control flags in the state budget. A fixed record determines the emission cursor through every gap, including the empty witness. At r≥Ω(H^β), β>1/2, the live scan/time ratio O(√H polylog N /r) vanishes. On raw-pair paths the decoder fits at the smallest length by b(1+η)<1/2+2δ. The restricted larger problem remains necessary for this proof unless d<2.

## A57b · Voronoi mass at polynomial slack

Let M=Θ(n^(1+γ)), γ>0 fixed, L=O(n). Use any ternary generator B with L rows, M columns and minimum row-word distance ρM for fixed ρ>0. Write Δ_c(v)=wt(v+c)−wt(v) on the ternary frequency cube for each nonzero row word c. Put D=n log^C n rounded up, for fixed positive C. For V requiring all Δ_c>2D and U requiring all Δ_c≥−D,

    Pr[V] ≥ 3^(−L) exp(−O(D√(n/M))),
    Pr[U] ≤ 3^(−L) exp( O(D√(n/M))).

A violation requires infinitely many codes with a larger asymptotic loss. No randomness assumption on B is made.

Indeed U meets every row coset and V hits each at most once. Replace each digit of uniform v independently by zero with probability p=8D/(ρM). Given any v in U, the conditional expectation of each new Δ_c is at least (1−p)(−D)+pρM≥7D. Each summand changes by at most two with variance ≤4p. Bernstein's inequality and a union over 3^L words give membership in V with conditional probability 1−exp(−Ω(D)). The new product law μ gives symbol zero probability (1+2p)/3 and each other digit probability (1−p)/3. Its log likelihood ratio relative to uniform has expectation ≤2Mp² by log(1+t)≤t and per-coordinate range ≤5p eventually. Hoeffding bounds the probability it exceeds 2Mp²+C' p√(Mn) by exp(−2C'²n/25). Choose C' large enough that this is exponentially smaller than 3^(−L). Thus

    (1−exp(−Ω(D)))Pr[U] ≤ μ(V) ≤ exp(O(D√(n/M)))Pr[V] + exp(−Ω(n))3^(−L).

This proves both bounds. In [PI-69](../../proofs/parity53.md) replace the interior modal set by V. Its D-neighborhood has no two different frequencies differing by a row word. Indeed if v₁+e₁+c=v₂+e₂ with v₁,v₂ in V and both errors of weight ≤D, then wt(v₁+c)>wt(v₁)+2D forces wt(v₂)>wt(v₁), and the reverse argument is impossible. The translated rank argument there gives, on every shallow parity cell of mass at least n^(−n),

    Pr[Bx=b | cell] ≥ 3^(−L) exp(−O(D√(n/M)))

for each b. Choose C after the observer resources so that the product approximant degree is below D. The false-hit loss is negligible.

## A57c · Simultaneous upper via the PI's clipped potential

Fix a finite J. Give each slot i a disjoint uniform bank of size M and a generator as in A57b. Impose equations B_i x_i=f_i, where each target has L_i=O(n) trits given by shallow parity functions of all raw digits and arbitrary earlier bank functions. Also allow independent raw data z. Include, optionally, a final target f_* of O(n) trits for the sums of O(n) disjoint R=ceil(n^.4)-digit blocks of z with the same access to earlier banks. Let L_* count these sums. For every prefix of slots with or without the final target, simultaneous success has probability at most

    3^(−Σ L_i−L_*) exp(O_J(D√(n/M) + n^.9 polylog n)).

For each fixed system approximate all target indicators simultaneously to pointwise success ≥1/2 by degree d=polylog n polynomials as in [G57b](../G/cycle57.md). Fix a realization retaining at least half the solutions. Over F₄ restrict characters to retained solutions. For slot i clip its frequency weight minus the minimum weight of its row coset at D_i=4^i D. Do the same at the optional last slot with the code of arbitrary constant translates per repeated block. Sum these defects as a potential.

If some clipped value reaches its cap, translate that slot to a coset leader, removing D_i. The inverse row character on solutions is the corresponding character of the target. Expansion costs O(nd) raw coordinates plus arbitrary earlier bank changes. The former increase potential by O(nd), since each edit increases one defect by at most two. The latter cost at most the sum of all earlier caps, below D_i/3. Thus all summands strictly descend when C is sufficiently large. Induction and dimension bound the number of retained solutions by the product of near-region counts with unused coordinates free. Without clipping one may instead take increasing γ_i with 4γ_i<γ_{i+1} and thresholds n^(1+γ_i/3), charging entire earlier banks to the next threshold for ordinary slots. Clipping removes this exponent deterioration.

In the final region the sum of the excesses of the winning digit over zero is ≤4^(J+1)D. At most O_J(n^.9 log^C n) blocks have excess greater than n^.1. Choices of exceptional blocks cost exp(O_J(n^.9 log^(C+1) n)). In every other block the allowed frequency fraction is ≤1/3+O(n^−.1) by PI-69's binomial estimate. A57b at D_i handles the ordinary slots. This proves the stated bound.

## A57d · The selected-answer endpoint

For each rational k>1 and specified dimensions 1≤u≤m≤n with u≥n^a for some fixed max(0.9,1−(k−1)/2)<a<1, including u=Θ(n/log n), the selected-answer assertion of [PI-76](../../proofs/compact55.md) is independent over V⁰(2) and its true universal parity expansion at gate budget n^k. It says every pointwise correct total decision circuit at every admissible n above the specified standard floor has a represented list of u distinct addresses and correct bits on every represented m-row list. Its negation requires one n, circuit and list refuting each such submission. Use the same bounded guards with intended values enforced at the designated length. The lower-bound construction only needs such dimensions on one unbounded sequence.

Choose 2(1−a)<γ<k−1. In the finite fragment use one chronological slot per call as in PI-71. Store one trit per bit of the **full normalized n-bit query**, active flag, decision and O(√n log n) compressed witness using dense small names and the long grid of PI-71. Invalid calls install a unique fixed inactive record. Repetitions duplicate the record and halt at their first earlier match. Encode bits by trits zero and one, prescribing the exact trit. Use [E54's tensor](../E/cycle54.md) per slot with h large enough that (1+γ)(1+1/h)<k. Unrolled circuits cost O_J(M(M^(1/h)+log M)) gates plus linear key comparisons. Round M to the indicated tensor sizes. Each bank is masked before arithmetic unless reached. All previously active bank wires are functions of earlier banks and shallow enable conditions, even when actual full gate vectors are returned.

Run the cell resampling of PI-71 with the standard answer and witness at each installed key. Earlier normalized requests remain unchanged, while exposed raw fields and previously returned vectors are recomputed. Protect all earlier discrepancy bits and guards including at the introducing edit. Small-cell losses remain negligible because the density increase per slot is at most 3^L_i exp(O(D√(n/M))) by A57b, and there are 2^O_J(n) cells. Compare to original product density separately for each fixed history of discrepancy indices. Choosing an index just restricts the measure on that history.

At a candidate submission after j slots, its support obeys the j equations in A57c. Their key targets are shallow actual normalized requests using earlier bank functions. The active tag is shallow. Guess the remaining decision and compressed witness fields in 2^O_J(√n log n) ways. Each guess imposes exact constants for those target coordinates. Replaying a normalized request uses only earlier truncated evaluations, with default on failure. This is the reason for imposing equations even at repeated calls. The submission outputs themselves are shallow given the j earlier bank functions.

For the list, group b=floor(.4 log₃ n) trit sums into w=floor(b log₂(3)/2) bits by reducing their radix numeral modulo 2^w. Use floor(m/w) groups and fixed padding. The v1 compiler from PI-76 applies with O(n^.4 polylog n)-gate tables per bit and o(n) unary serialization. For each correct full prediction guess the preimage rank per group among ceil(3^b/2^w) options. A fixed guess yields shallow sum targets by truth tables. A57c pays 3^−b per group against that guess count, net at most 2^−w(1+O(n^−.2)). Patch uncovered rows as in [X55b](../X/cycle55.md) at cost O(m 2^(m−u)) guesses. Arbitrary defaults for invalid formats and unused inverse ranks only enlarge upper bounds.

Multiplying by the density bound, **all** factors 3^L_i cancel. Summing over guessed fields, patches, discrepancy histories and J yields total abort probability at most

    2^(−u) exp(O_J(D√(n/M) + n^.9 polylog n)) = o(1).

The fragment precedes all degree and polylog choices. Compactness and the ground hull give the specified negation with every individual evaluation and correct internal answers. Standard concatenation supplies the opposite nonproof. The same calculation works for [G55b](../G/cycle55.md) with r=o(u), using the Hamming loss H₂(1/4)u and o(u) tuple costs there.

This removes a fixed-factor loss per record by counting the support of the records already installed. The remaining loss comes partly from the repeated-block list. To falsify this argument find a replay accessing a future decoder or an equation whose earlier-wire cost exceeds the chronological margin. Run python3 -B verify.py --lean from atg for inherited finite controls. The mass and asymptotic bounds are analytical.
