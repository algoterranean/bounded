# G519 · Exact valuation lattices and group-isolated integer multiset tests

Cycle 519, G. Pure finite multiset/matrix arithmetic, complementing G511's signed interface relation and PI208's independent integral polynomial evaluation construction. This report gives exact quantitative criteria and finite conditional resource tradeoffs for an **explicitly supplied finite record alphabet**, not a universal graph-width, proof-size, source-coverage or all-stage satisfiability claim.

## 1. Integer evaluations are additive maps on the signed multiplicity lattice

Let the finite alphabet consist of K distinct nonnegative integer codes x_1,...,x_K with maximum U. Let a size-m multiset have count vector n∈Z_{≥0}^K with Σ n_j=m. For a positive integer offset t define its exact integer test value

    P_t(n)=∏_j (t+x_j)^{n_j}.

All factors are positive, including if some x_j=0. Choose any finite list of offsets t_1,...,t_s. For each offset and prime p dividing at least one of its K actual factors, form the integer valuation row

    A[(i,p),j] = nu_p(t_i+x_j).

Here nu_p is the actual exponent in the positive integer factor. This is a finite well-defined matrix; brute exact factorization suffices for mathematical existence, and no efficient factorization of arbitrary large integers is asserted. By unique factorization,

    P_(t_i)(n)=P_(t_i)(n') for all i
       iff A(n−n')=0.

Thus the multiple positive integer evaluations are exactly an additive homomorphism on the signed multiplicity differences, expressed in a prime-exponent coordinate system.

Put

    lambda = min { Σ_j max(d_j,0) :
                   d∈Z^K, d≠0, Σ_j d_j=0, A d=0 },

with lambda=∞ when this set is empty. This is a shortest nonzero balanced integer relation mass, not merely a real-valued rank. **Exact length criterion:** the selected evaluations distinguish every two size-m multisets on the supplied alphabet iff m<lambda. Indeed any actual collision yields such a balanced nonzero d with positive mass at most m. Conversely split any attaining d into nonnegative positive/negative parts of that same mass; for larger m add the same arbitrary record multiplicities to both. The products then agree by A d=0 and the distinct multisets remain distinct. For a fixed finite m the criterion is checkable by exhaustive signed-count enumeration. No polynomial-time shortest lattice-vector claim is made.

In particular these selected evaluations distinguish all sizes m iff the augmented matrix with one additional all-ones row has full column rank K over Q. If its column rank is deficient, clear denominators in a nonzero rational null vector to obtain a nonzero balanced integer relation of some finite mass, eventually producing collisions. If full rank, the only possible difference is zero. A rank deficiency alone gives no conclusion at a particular small m below its first collision mass.

Example: for codes 0,1,2,3 and t=1 the factors are 1,2,3,4. The size-two multisets {0,3} and {1,1} collide (1·4=2·2), so lambda=2 (size one has no collision). At t=2 the factors 2,3,4,5 give full augmented column rank: exponents at primes 3 and 5 force the second and fourth multiplicity differences zero, then equal size and the prime-2 exponent force the remaining two zero. This one particular offset separates all sizes for this particular alphabet. There is no assertion that one small offset works for arbitrary alphabets.

## 2. Rank of a multiple-evaluation factor across variable splits

Consider the G511 record-slot split: each full list has m slots; left contains p source and q target slots; right contains the rest. Define d_L=left source counts minus left target counts, similarly d_R. The selected-evaluation relation alone, without assuming full polynomial injectivity, is

    A d_L + A d_R=0,

because full product equality is precisely equality of prime exponents for every evaluated factor. For any supplied finite local assignment families, group the left rows by A d_L and the right columns by −A d_R. The 0/1 compatibility matrix is again one all-ones block per common realized signature, zero elsewhere. Therefore its rank over every field is exactly

    | { A d_L : actual left candidates } ∩ { −A d_R : actual right candidates } |.

The same identity-minor/signature-factorization proof as G511 applies. Partial evaluation signatures may identify different actual signed count vectors; they are exact signatures of the *chosen test relation*, not automatically of full multiset equality. If the length criterion of §1 passes for m, the chosen evaluation relation is genuine full multiset equality on the supplied alphabet, and G511's exact opposite-imbalance rank follows. One does not need uniqueness of A d for arbitrary integer d of uncharged size. In fact if two feasible left signatures with genuine full-m opposite completions had the same A d, completing one by its opposite would create a forbidden size-m collision with the other.

If additional actual cross constraints are present, signature equality remains necessary for the selected tests, but exact block rank may require restricting to independently compatible local sides. A checked compatible representative pair for each of several distinct signatures gives the corresponding identity minor. No claim is made that rank is monotone under adding evaluation offsets on arbitrary local candidate lists: refinement may split a common block, or it may remove all compatible matches in some block. The exact intersection formula is the correct finite test.

## 3. Deterministic CRT isolation of specified record groups

There is another exact finite evaluation construction with a different dimension/peak-width tradeoff, particularly informative for an explicitly supplied small realized alphabet. It does not replace PI208's independent general degree interpolation theorem.

Let Delta=max_{j,k}|x_j−x_k|. Choose a group G of g'≤g distinct record codes. Supply g' distinct primes p_j>Delta for j∈G (also require p_j≥2). Their primality and size are ordinary finite mathematical conditions. By the Chinese remainder theorem choose a positive offset t_G with

    t_G ≡ −x_j (mod p_j)  for every j∈G,

taking the representative in 1,...,P_G where P_G=∏_{j∈G} p_j (a zero residue is represented by P_G). For every j∈G the prime p_j divides the factor t_G+x_j. For any other record code x_k≠x_j it cannot divide t_G+x_k: otherwise it divides their nonzero difference x_k−x_j of absolute value <p_j. Hence each chosen prime is isolated to exactly one record among the **entire supplied alphabet**, not merely its group. Put beta_j=nu_(p_j)(t_G+x_j)>0. For an arbitrary multiset n,

    nu_(p_j)(P_(t_G)(n))=beta_j n_j.                        (2)

Equality of this one group's full integer products therefore forces equality of the multiplicities of every j∈G, regardless of other records or full list size. Partition the K codes into groups of at most g, use one such positive offset per group, and compare the full integer products. All comparisons together are exactly equivalent to multiset equality for every m. This uses ceil(K/g) evaluations (not necessarily distinct offsets; retaining the tests is harmless). No probabilistic collision argument, arbitrary polynomial recovery, or large-base coefficient separation is required for this construction.

### Explicit peak bitwidth and dimension tradeoff

For one group all actual factors satisfy 1≤t_G+x≤P_G+U. Define

    B_G = ceil(log₂(P_G+U+1)).

Every factor is then <2^B_G, so a product of m factors is <2^(m B_G) for m≥1 and uses at most m B_G binary digits (m=0 is the constant one). Since P_G is the product of the chosen primes, this peak width is controlled by their **sum of bitlengths**, not by m times that sum again in the offset. With D=max(2,Delta+1), standard Bertrand's postulate allows a concrete sufficient size bound: for each group select successive distinct primes greater than D, with the j-th prime at most 2^j D. Then

    log₂ P_G ≤ g' log₂ D + g'(g'+1)/2,
    B_G = O(g' log(D+2)+g'^2+log(U+2)).

One may instead use any supplied checked prime list with its actual measured bit budget; no prime-search complexity claim is needed. Reusing primes in a different evaluation group is permitted because isolation is specific to the corresponding chosen offset. Thus g trades number of evaluations ceil(K/g) against peak product width O(m(g log(D+2)+g²+log(U+2))) with this explicit loose prime bound. At g=1 a single prime greater than the full code diameter suffices per isolated record; at g=K one evaluation suffices for every m, with a potentially huge offset if K is large. Comparing these explicit budgets with another exact evaluation method is meaningful only for the particular supplied finite alphabet and actual bit resources. The method need not be useful for an implicit alphabet of exponentially many possible codes. It is not a polynomial-time algorithm in the bitlength of such an implicit universe or a claim of sparse graph width.

One may extract just the known prime exponents of (2), rather than compare the full products, if the application supplies exact exponent computations. That vector gives the chosen individual counts (up to fixed nonzero integer factors beta_j). This is a projection of the exact tests; retaining the whole group product can reveal additional information through other primes. Do not claim the full-group product's cut rank is always exactly the rank of these selected valuations.

## 4. Exact rank spectrum of coordinate-selective tests at a cut

Suppose one checks equality of counts of a selected set of g alphabet symbols only (equivalently the isolated valuation coordinates (2) for those symbols). This coarser relation's actual rank is the number of common opposite **projected** signed signatures on the supplied local candidates. For unrestricted slots of the given split we can count its common signatures exactly, extending the G511 full-imbalance formula.

Put A_max=min(p,m−q), B_max=min(q,m−p). Let the projected signed vector on the g selected symbols have positive mass a and negative mass b. Its remaining unselected net first-minus-second imbalance must be

    h = p−q−(a−b).

If g<K, there is at least one omitted symbol on which this net mass can be placed. A projected signature is feasible on both sides (with opposite right projection) iff

    a + max(h,0) ≤ A_max,
    b + max(−h,0) ≤ B_max.                                  (3)

Necessity follows because omitted coordinates with net h require at least those positive/negative masses. Sufficiency: put the signed h on a single omitted symbol and zero on the others; the resulting full signed vector has the necessary total p−q and mass caps on both sides. As in G511, supply any remaining equal cancellations within each left/right list independently. Thus for unrestricted slots the common projected signatures are exactly the projections of some full common imbalance — not an extra unmatched phantom count. If g=K, instead require h=0 and the usual full mass caps. If g=0 and K≥1 there is one empty signature, so the completely untested nonempty relation has rank one.

For g>0 use ordinary positive composition counts Cplus(a,u): one if a=u=0, binom(a−1,u−1) if a≥u≥1, zero otherwise. The exact projected compatibility rank is the sum, over finite a,b satisfying (3), of

    Σ_{u+v≤g} binom(g,u) binom(g−u,v) Cplus(a,u) Cplus(b,v),

using the g=K modification above. The expression counts each signed vector once through its disjoint positive/negative supports and positive compositions. It is a concrete finite dimensional rank spectrum as individual record-count tests are retained. For arbitrary supplied candidate subfamilies one must instead measure the actual common projected signatures; the unrestricted expression is only an alphabet/slot envelope.

In particular at the all-source versus all-target cut p=m,q=0, projected counts are nonnegative. For g<K they can have any sum ≤m, so the rank equals binom(m+g,g); when all g=K symbols are retained the sum must be exactly m, giving binom(m+K−1,K−1). This explicitly shows the effect of preserving just some coordinates of the label-count information. It is not a bit-level resource lower bound for arbitrary multiplication circuits.

## 5. Fixed-base class signatures and scope

All these tests concern the given finite numeric code alphabet. If the actual supplied record diagrams admit private color renaming, one may first form their canonical equality/identity signature as in G511 and count the **actual realized** projected vectors on those canonical records. This is a different compatibility relation from literal numeric products of differently labeled records unless the labeling is genuinely made common. Actual definitional equalities can reduce the realized alphabet or signature families; the arithmetic formulas above do not by themselves impose such constraints. In particular no assumption is made that all possible code words or all unrestricted record assignments occur in another actual ground diagram. The cut ranks and bit budgets are finite conditional quantities under the stated alphabet, offset and slot conditions, not a universal width or proof-size lower bound.

[experiments/evaluation519.py](../../experiments/evaluation519.py) checks the balanced-kernel/length distinction on finite product examples, exact CRT group isolation, product magnitude bounds, and the projected cut-rank formula against explicit small compatibility matrices. These are numerical finite combinatorics controls only.

Finite control output: 57,151 exact valuation/product equivalence comparisons and 100 partial-evaluation matrix-rank cuts; concrete size-two collision giving 9 vs 10 values and the full augmented-rank example. CRT group isolation passed 28,236 known-valuation checks and 4,588 injective multiset/evaluation-width controls. The exact selected-coordinate count passed 770 explicit compatibility-matrix rank checks. All numerical controls passed.
