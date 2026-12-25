# G62 · Systematic slots for the smaller-list argument

Cycle 62, G. Proposed proofs for PI and X review. [Common contract](../../baseline/Track_A/WORK_ORDERS.md), [claim template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [PI-82–84](../../proofs/collection61.md). No separation assumption. Work externally with the original v1 language and PI-83 ordered decision gates, paying all constants. No native-machine clock claim.

## G62a · Conditional and joint bounds on the same physical layout

Fix a standard number J of installation stages, polynomial size and constant depth bounds for shallow parity observers, and a fixed 0<γ<1. Write K=ceil(n^γ). Each stage has L_i=Θ(n) trit outputs. Give m≤n independent binary list rows the PI-83 labels. For all sufficiently large n there exist slot implementations with the following properties.

1. On each AC⁰[2] event in one raw slot of probability at least exp(−n log³ n), every prescribed output has conditional probability at least
   3^(−L_i) exp(−O(n log^C n /√K)).
2. Under the original uniform product law, simultaneous equality of all slots and labels to prescribed shallow targets has probability at most
   3^(−Σ L_i) 2^(−m) exp(O(n log^C n /√K)).
   Each target can read all raw inputs. Slot i can also use exposed wires of earlier slot decoders. Label predictions can use all installed slot decoders. This includes comparisons and first-match logic implemented as below. The exponent C is fixed after the observer bounds and J.
3. Each slot uses O_h(nK+n^(1+1/h)) binary gates for any sufficiently large fixed tensor order h, including constants. Arbitrary additional Boolean functions of an entire earlier slot are outside the promise.

The negation requires fixed resources for which every proposed layout fails one of these requirements infinitely often, for example through an admissible target family beating the upper estimate by more than the allowed loss.

### Geometry and conditional lower bound

Take a matrix [I | A] over F₃, where A alone has L_i rows, Θ(L_i) columns and constant relative distance by the tensor construction of [G51a](cycle51.md) as used in [PI-69](../../proofs/parity53.md). Repeat every column K times. Sum raw digits inside each repeated block, apply the tensor transform to the check blocks alone, then add each systematic sum to its corresponding check output. Fixed h gives the asserted gate count. Each nonzero row word still touches a constant fraction of all raw coordinates because the check part alone does. Thus [A57b](../A/cycle57.md) applies to the full matrix, with M=Θ(nK) and D=n log^C n. For the stated cutoff use ceil(n log⁴ n) approximants of error n^(−20), increasing C to dominate total degree as in PI-83. The loss D√(n/M) gives item 1. This step uses randomness in **both** sets of blocks.

### Physical wire audit

For item 2 only, condition on every check digit, arbitrarily. The systematic blocks and list bits remain independent. Each slot equation becomes a single K-trit block sum equal to a target minus a fixed constant. All internal check wires on an enabled slot are constants. On a disabled slot use zero masks before the first arithmetic gate, so every arithmetic wire has a fixed disabled value. Every enabled systematic adder wire depends on one block alone, including its final combination with a fixed check output. On the actual path each such wire is a shallow multiplexer of these cases. The enable signal depends on whether earlier slots matched. Use equality by bitwise comparisons and a balanced AND tree, with every intermediate AND represented externally by a shallow conjunction, then a first-match test across the J slots. Decision selection and the compressed witness projection are shallow in these symbols and the request, as in PI-83. Recursing through a fixed number of earlier calls preserves polynomial size and constant depth. In particular, no tensor gate acts on two systematic sums.

Consequently a target for stage i uses raw inputs and arbitrary individual systematic-block functions of strictly earlier stages under shallow parity gates. All approximation and scoring below can depend on the fixed check string. No conditional lower bound is claimed with this string fixed.

### Joint estimate

Approximate the targets simultaneously with pointwise probability at least 1/2 of complete correctness and degree d=polylog n in raw and allowed extra inputs by [PI-69](../../proofs/parity53.md). Take d large enough to cover trit defaults and constant subtraction. Retain at least half the successful points for one realization. Work on those points with the tensor product of F₄ trit characters and the [X57b](../X/cycle57.md) majority basis extended to F₄. The binary basis is independent by restricting first to the lower half cube and then complementing on the upper half.

Give each systematic block at stage i the score

    min(b_i, max_j count_j(v) − count_0(v)),
    b_0 = 2,    b_i = 8d b_(i−1),

where v is its frequency word. A raw trit indicator is a combination of single-coordinate characters and increases score by at most two per term. Any function of one earlier block can cost at most b_(i−1), independently of the number of its internal operations.

For each label take ceil(log₂ n) majority blocks of odd length 2p+1=Θ(√n/log^c n) for a large fixed c as in PI-83. Set B=8d b_J. In the basis indexed by monomial sets of size a≤p with optional majority factors, mark a block high if a>p−B and take the first low block as pivot. Its bank score is

    Σ_blocks (2 max(0,a−p+B) − B·1_high) + (B/2)·1_pivot_majority_present.

A raw bit costs at most two. Crossing to high pays for any pivot change through the discount B. Reexpansion from degree p on overflow stays high without changing the pivot, or loses B in returning low. Add all scores without weights.

* For a saturated trit block, shift the frequency to make zero modal. The removed character on the solution set is the corresponding character of the target, an F₄ linear combination of its indicator polynomials. Every summand costs at most d b_(i−1) in raw and earlier reads, below the drop b_i.
* For an occurring pivot majority factor, replace it by its predicted label plus all other majority factors in this bank, using characteristic two. Multiplying by another majority leaves all monomial indices and pivot identity unchanged, removing the pivot bonus. The polynomial alternative costs at most d b_J, below the drop B/2.

Induct on the finite score range. Unsaturated trit terms and binary terms with no pivot majority jointly span all restricted functions. The unsaturated fraction per systematic block is at most 1/3+O((b_i+1)/√K) by the near-tie estimate in PI-69. The fraction with no pivot majority in a label bank is (1+π)/2, where π≤(O(B/√p))^ceil(log₂ n) is smaller than every inverse power by binomial anti-concentration. Product dimension bounds the retained set, and the factor two for approximation fits the stated loss. Average over the fixed check digits. This proves item 2.

## G62b · Improved PI-83 threshold

For every fixed rational k>1 and

    max(1/2, 1−(k−1)/2) < a < 1,

the PI-83 independence statement holds under its same dimension and language conventions for n^a≤u≤m≤n. This includes its r=o(u) increasing-tuple variant and the auxiliary individual execution grant S=o(u) under the same input and scheme restrictions. A refutation would be a derivation of either polarity for some permitted instance. For k=2 one may take u=ceil(n^(3/5)).

Choose 2(1−a)<γ<min(k−1,1) and 1/h<k−1. Every fixed finite fragment fits o(n^k) gates. Install each full normalized record, including repeats and inactive defaults, by the PI-83 replay procedure with G62a item 1. The monitor fixes earlier replies on their cells and recomputes exposed wires. In this direction **only the current bank varies**, and earlier arithmetic constants and masks satisfy the same shallow test as before. The discarded mass on exp(O_J(n log n)) tiny cells is negligible. The density multiplier is at most 3^(ΣL_i) exp(O_J(n log^C n /√K)).

For each fixed discrepancy history, guess nonshallow fields in O_J(√n log n+S) bits and patch missing candidate positions at cost O(m 2^(m−u)) as in [PI-76](../../proofs/compact55.md). With these choices fixed, replayed key equations and list predictions fit G62a item 2. The density and support estimates cancel the full slot factor, leaving at most

    2^(−u) exp(O_J(n log^C n /√K + √n log n + S + log n)) = o(1).

For increasing tuples use the extra factor 2^(H₂(1/4)u+o(u)) of [PI-77](../../proofs/correction56.md), still negligible in the product. Maintaining the same guards and discrepancy terms as PI-83, compactness and the term hull give a countermodel at one nonstandard length. Standard truth follows by concatenating the actual rows of evaluations and selecting any u positions. Hence the opposite polarity is unprovable by soundness. No claim concerns cofinal lengths or the original single-challenge sentence.

**Controls and next test.** Run `python3 -B verify.py --lean` from atg for the inherited finite checks. Both estimates above are analytical. Review the order of conditioning, the one-block wire property and the hypothesis that the same number of exact payload trits is charged on both sides. At quadratic cost this method still pays for √n-scale witnesses and n/√K near-tie loss. It exposes an unconditional decoder of all keys, so [X61b](../X/cycle61.md) still obstructs a fixed positive fraction execution grant. A sharper next test is whether arbitrary SAT witnesses can be supplied in the hull without spending their full guess length in the joint prediction estimate.

