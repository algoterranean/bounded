# R3413 — samplable moderate average hardness and a comparator-size interpolation

Two external conditional consequences for Oliveira 5.8(a,b), not
conventional P vs NP independence. R3405 removed permutation and
regularity from the prior stretched-exponential OWF sufficient
condition. The first result here removes the OWF requirement entirely:
standard mild decision hardness of NP under an arbitrary efficiently
samplable distribution, with a stretched-exponential nonuniform size
bound, suffices. The second calibrates weaker sub-subexponential
hardness against a larger quasi-/near-polynomial comparator. These
are not claimed to follow from P≠NP, ordinary OWF, PH noncollapse,
or consensus hardness conjectures at their stated quantitative rate.

## 1. Distributed decision hardness premise

Fix a polynomial-time sampler S_n on s(n)-bit uniform coins with
output y of fixed polynomial length m(n) (injectively pad
variable-length outputs if needed), and a fixed NP verifier V(y,w)
for language L with witness width b(n) polynomially bounded on these
outputs. Use a canonical fixed padded width b(n), force padding
zero; all actual accepting witnesses correspond to encodings.
Suppose that at infinitely many parameter lengths n, every Boolean
circuit of size ≤2^(n^gamma), for some fixed gamma>0, decides
L(S_n(U_s)) with error ≥rho(n), where rho(n)≥1/(n+2)^c0 for fixed c0.
A different equivalent strong formulation uses any lower bound on
success or error with inverse-polynomial gap. We require actual
two-sided average decision hardness against nonuniform circuits,
not only errorless/heuristic-abstention hardness, or worst-case
hardness, or computational hardness of predicting random coins.
This is a quantitative distributional NP hardness hypothesis,
classically considered in average-case complexity. The sampler
need not know satisfying witnesses, need not produce all positives,
and may have arbitrarily nonuniform/many-to-one image distribution.

**Theorem:** for this hypothesis, for every fixed exterior a≥1
there is an exterior b≥1 such that ordinary PV1, even true U_FP,
cannot prove the original LogLog `LB_wst(n^a,n^b,n0)` co-nondeterministic
vs nondeterministic circuit sentence for any n0, and hence cannot
prove the corresponding average-case statement requiring a nonzero
mismatch count. The extra premise is the distributed hardness
above. This generalizes R3405 (quantitative OWF inversion) and
does not assume existence of any cryptographic primitive; it is
consistent with studying Pessiland-type assumptions where hard
average-case problems exist but OWFs are not posited. We do not
assert a nonrelativized separation, or claim actual Pessiland exists.
No conditional two-sided independence of the lower-bound sentence
without separate standard truth premise.

### Fused compression, then independent witness isolation

Write p_y=Pr[S_n(U_s)=y], and k(y)=floor(−log₂ p_y), so
0≤k≤s and 2^(−k−1)<p_y≤2^(−k). R3405's first hash construction
works with S in place of f. Uniform independent affine h maps
m-bit strings to s+6 bits and g maps s-bit sampler coins to s+2 bits.
For chosen k use prefixes h_{k+6},g_{s−k+2}. Set a's first k+6
bits to h(y), append independent uniform tail. For the correct k,
with probability ≥23/256 there is **exactly one global sampler
seed** r passing
    h_{k+6}(S(r))=a_prefix, g_{s−k+2}(r)=0,
and it maps to y. Proof: mean surviving seeds of y fiber
λ∈(1/8,1/4]; pairwise-independent second moment gives probability
exactly one ≥3/32; union over at most 2^s other seeds is ≤1/256.
No dependence on knowing p_y. This is the localized specialization
of classical Impagliazzo–Levin compression, using an isolating
rather than merely positive expected seed count.

For positive y let W_y be all padded accepting witnesses. Independently
sample affine hash t on b bits with b+1 output bits. Choose
j=ceil(log₂ |W_y|)+1 among 1..b+1, giving mean in (1/4,1/2].
By the same second-moment argument exactly one accepting witness
satisfies t_j(w)=0 with probability≥1/8. The sampler-good event and
this witness isolation are independent conditional on y, hence
both occur with probability≥23/2048>1/100 on each positive y.
Do not confuse sampler seed and NP witness; they need not have
the same length or contain information about one another.

Define one NP decision predicate on fixed padded uniform input
(k,j,i,h,g,t,a,ignored padding) with i∈[0,b):

    ∃r,w :
       h_{k+6}(S(r))=a_prefix AND g_{s−k+2}(r)=0
       AND V(S(r),w) AND t_j(w)=0 AND w_i=1.

Use fixed bit-field lengths K=ceil log₂(s+1),
J=ceil log₂(b+2), I=ceil log₂(max(2,b)) for the integer fields,
reject invalid indices. All actual witness lengths, affine matrices,
sampler and V computations polynomial in n. Use an increasing
polynomial overall length N(n) large enough for fields and later
error threshold. It is an NP predicate, not a unique-witness
promise language; on non-good inputs the existential semantics
are still well-defined. The same fixed witness is determined by all
bit answers on GOOD, so no arbitrary independent choice of witness
bits occurs there.

### Domination and averaging, no correctness condition on negative y

Let a deterministic circuit C for this one predicate have
uniform N-bit error eta. To try solving an actual input y, enumerate
all k=0..s and j=1..b+1; at each pair repeat R=n+2 times (or any
fixed polynomial sufficient for desired inverse-poly loss). Each trial
samples common h,g,t and suffix a, queries C on all i and ignored
padding, interprets bits as w, and tests V(y,w) directly. If any
valid witness found return YES; else NO. In particular it NEVER
misclassifies negative y. For positive y the correct k,j appear in
the enumeration. Across those R independent good-isolation trials,
probability none GOOD is ≤(1−23/2048)^R≤rho/4 for large n,
because rho has a fixed inverse-poly lower bound. No need to
recognize correct k,j or GOOD, and earlier successful guesses only help.
Padding sampled uniformly (per query or shared; each marginal
uniform suffices). We analyze only bit errors on GOOD queries
from correct k,j; bad encodings and other trials do not spoil a
correct witness already found.

As in R3405 use an **unnormalized good-event measure** summed over
bit positions. A full query q on GOOD determines at most one y:
the seed hash conditions globally isolate one r, then y=S(r).
The correct j for a given y is fixed; any ambiguity in j is
included in the actual field. For given y, correct k,j, i,
the ratio of this query's sampling/subprobability weight to
its uniform cube weight is at most
    p_y * 2^(K+J+I+k+6) ≤ 2^(K+J+I+6) = F.
The affine matrices h,g,t, suffix and ignored padding are all
uniform, cancel in ratio. Because y is unique on GOOD, no additional
many-to-one sum multiplies the bound. This assertion is not
domination of all compressor outputs or domination conditional on
GOOD normalized. Summing the uniform error set with this ratio
bounds Pr[GOOD and some of b-bit witness queries erroneous]
in each trial by F*eta. The I field already pays the bit-index
union; all k,j multiplicities similarly included in K,J. Across R
trials loss ≤R*F*eta by union bound (no independence of C errors
assumed). If N(n)≥4 R F/rho(n), then eta≤1/N ensures ≤rho/4
lost success. All parameters polynomial, so choose a sufficiently
large fixed polynomial N using the known lower bound on rho
(no computation of actual rho). Hence accuracy over y and coins
is ≥1−rho/2. Fix all reduction coins nonuniformly to preserve
average accuracy. This uses one C for a single length N(n); no
assumption of simultaneous hardness or easiness at any other
length. Since reduction repetition and instance checking use
poly(n) copies of C and FP operations, choose delta>0 small
enough that if size(C)≤2^(N^delta), total circuit size is
≤2^(n^gamma) at large n. Contradicts distributed mild hardness
at its infinitely many hard parameters.

Thus at infinitely many increasing N there is one polynomial-size
NP predicate family with uniform-cube error >1/N against size
2^(N^delta). Apply Li–Oliveira's pointwise Theorem 2.7 (i=1):
[Li–Oliveira arXiv:2305.15235, §2.5 and Appendix C](https://arxiv.org/pdf/2305.15235).
Its amplified family has polynomial length, fixed-polynomial
nondeterministic size and stretched-exponential deterministic
size/advantage hardness AH for some smaller positive exponent.
Uniformity of amplified family unnecessary by the existing R2737
teacher construction. R2721/R2737's fixed-degree NW selector
construction then yields the claimed polynomial-regime unprovability.
R3405 used the special relation w=r in an inversion problem and
did not require this extra independent witness hash. No separate
OWF security or proof source factorization appears now.

### Prior art and exact scope

The qualitative transfer from arbitrary samplable distributions to
uniform decision/search hardness is classical: [Impagliazzo–Levin
FOCS 1990](https://www.cs.bu.edu/fac/lnd/pdf/samp.pdf), and
[Bogdanov–Trevisan, Average-Case Complexity, Theorems 26,29,30
and proof details §§4.2,5.1](https://arxiv.org/pdf/cs/0606037).
Theorem 29's compression and Theorem 26's witness isolation are the
exact ingredients; this is a direct fused, pointwise nonuniform
quantitative proof with one NP predicate/padded length, not a new
qualitative distributional completeness theorem. Standard OWF
implies hard-on-average NP under samplable distributions; inverse
general implication is a major open question. No claim the combined
5.8 statement is unprecedented; the contribution is the precise
quantitative sufficient premise and its interface to prior R2721
polynomial comparator. Primary [Oliveira survey Open Problem5.8](https://arxiv.org/pdf/2504.04416);
(a) polynomial size regime, (b) worst-case ND, (c) deterministic
average-case, (d) stronger theory. This is only conditional (a)
and (b), no (c),(d). The actual P≠NP question remains separate.

## 2. Explicit comparator interpolation for weaker hardness rates

The same transfer is valid for a monotone very-superpolynomial
nonuniform decision-size hard bound T(n), by choosing a smaller
size function s2(N)≤T(n)^ε with N=poly(n) (ε fixed <1 and leave
polynomial simulation slack). E.g. take s2(N)=floor(T(floor(N^α))^α)
for α<1/deg N. For arbitrarily sparse hard n this is still a
pointwise result. Li–Oliveira2.7 provides a hard family on length M
with size and inverse-advantage threshold H(M) of the form
s2(M^γ_LO)^γ_LO. It suffices that H is very large relative to
the actual label and full source replay costs below.

For a target input length n0' (call it n in the circuit sentence),
fix a, and let label length L=O(n^a log n+n). For infinitely
increasing hard lengths M of H, choose n determined from M, tending
to infinity, so M≥n^(a+1). Choose prime p∈[M,2M], pad and use the
same actual graph-polynomial design J_(C,x) of R2721: label as
coefficients, p points, pairwise intersection ≤ceil(L/log₂ p).
Complete teacher gate/descriptions/Val witness size polynomial in
M and n, hence at most M^D for some fixed exterior D independent
of the hypothetical proof. A fixed comparison cap s_cmp(n)≥M^D
therefore admits actual D_w,C. The same finite proof extraction,
bucket selection, actual overlap tables and pinned source replay
have predictor size and reciprocal advantage at most
    2^{O(n+L+log M)}
where proof constants can be arbitrary fixed and do not enter D.
This follows explicitly from R2721: full physical circuit output
poly(M), marker 2^n and fixed FP source, ≤2^{L} buckets, pairwise
intersection ≤L, fixed finite rounds; no polynomial-in-n restriction
on M is needed in these estimates. Therefore if
    log2 H(M) / (n+L+log M) → ∞
and teacher cap fits, hypothesized proof contradicts the hard
family. This is a direct rate substitution into prior LO
witnessing, not a new proof extraction method. Cap fixed independently
of proof rounds/runtime.

Example A: Assume distributed mild decision hardness (or quantitative
OWF via R3405) against size
    T(k)=2^{2^{(log₂ k)^eps}}
for fixed 0<eps<1, infinitely many k. This is much smaller than
2^{k^gamma} for every fixed gamma>0. After polynomial padding and
amplification log₂ H(M)≥2^{(log₂ M)^eps'} for some fixed eps'>0
smaller than eps. Choose integer t>1/eps', t≥2, once beforehand.
For every hard M, put u=floor((floor(log₂ M))^{1/t}), n=2^u.
Then u^t≤log₂ M<(u+1)^t+1, so log M=Θ(u^t) and n→∞
even if hard lengths arbitrarily sparse. M≥n^(a+1) eventually.
Teacher M^D fits fixed
    s_cmp(n)=2^{ceil(log₂(n+2))^(t+1)}
since D*log M=O(u^t) ≤ u^(t+1) eventually. Predictor log cost
O(n^a log n+log M+n), dominated by 2^{u^{t eps'}}=log H
since t eps'>1. Hence original worst-case ND lower-bound sentence
with fixed quasipolynomial comparator is not provable, and neither
is corresponding average LB. This is an intermediate improvement
between LO unconditional 2^{n^δ} comparator and R3405/R3413
conditional polynomial comparator. LO unconditional theorem at
a *larger* comparator does not entail nonproof of this smaller one.

Example B: A still sub-stretched-exponential hardness scale
    T(k)=2^{2^{log₂ k/log₂ log₂ k}}
(up to finite small-length definitions) yields
log H(M)≥2^{c log₂ M/log₂ log₂ M} some c>0 after polynomial
padding/amplification. Choose fixed large C with c C/2 > a+2.
Let u be largest integer ≥2 with
    C u ceil(log₂(u+2)) ≤ floor(log₂ M),
n=2^u. Then log M=Θ(Cu log u) and log log M≤2 log u eventually,
with lower >= C u log u; teacher M^D fits
s_cmp(n)=(n+2)^{B ceil(log₂ log₂(n+4))}
for some fixed exterior B depending C,D, independently of proof.
Hardness log ≥ 2^{(c C/2)u} dominates n^a log n. This is
near-polynomial comparator (n^{O(log log n)}). Again rates
are conditional, not ordinary OWF security and not full polynomial
5.8(a) at this weaker hardness.

In contrast if H(M) only superpolynomial with no quantitative
rate, no guarantee log H(M) outruns n^a when M is a fixed
polynomial in n. Even quasipolynomial H(M)=2^{(log M)^k} cannot
cover the R2721 predictor with polynomial M. Choosing M exponentially
large to compensate breaks the polynomial comparator size.
This specifies the proof-specific quantitative obstruction to
deriving the polynomial case from plain OWFs by this method;
it is not an impossibility theorem for other proof techniques.

## 3. Mechanical checks

Tradeoff3413.lean: five clean standalone Lean 4.26 principal checks,
one axiom-free, no sorryAx. Checks independent good-event product,
repeat/field probability domination multiplication, global sampler
seed plus unique witness coherence, bounded inverse-power rounding,
and one additional fixed comparator log exponent absorbing constant
compiler overhead. Full asymptotic transfer and literature
amplification are mathematical, not checked object PV proof.
controls.py tests tiny actual many-to-one sampler with both positive
and negative NP instances and independent witnesses; native raw CNF
Val for explicit gate/hash relation, plus sparse hard log-scale
inverse arithmetic. No cryptographic hardness claimed for fixtures.

Native stdout: 8,360 distributed sampler trials (3,740 positive),
295 joint good/disjoint encodings, 1,471 coherent witness-bit
checks, 640 actual raw Val comparisons and 13,838,016 encoded bits.
168 sparse integer hard-length/comparator controls. These are
noncryptographic finite source/parameter checks.

For the two intermediate regimes the target is the same literal
LogLog LPV circuit quantification with a fixed explicit bound
function (integer ceilings as written), not an informal asymptotic
replacement. The numeric value of the comparator cap and its binary
representation are FP-computable from n (bitlength poly(log n));
for forming the actual code/witness size predicate one can use the
supplied physical LogLog marker, as in LO. Choose integer log
functions by binary length/ceiling, using fixed exterior t,B; all
constant rounding slack absorbed before the proof. No claim that
a quasipolynomial-length word is constructible in FP from an
unpaid n-bit numerical input.
