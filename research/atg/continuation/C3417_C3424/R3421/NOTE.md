# R3421 — two recognizable hardness assumptions for the polynomial Oliveira 5.8 route

Both results are conditional standard external mathematical implications for
Oliveira's actual LogLog lower-bound statements, not conventional P vs NP
independence. Neither assumes a particular PV proof form or changes the target
sentence. C3405 supplied arbitrary stretched-exponentially hard OWFs;
R3413 supplied mildly hard NP decision on any P-samplable distribution at
stretched-exponential circuit sizes. Here we identify concrete instances with
explicit parameters, rather than claim a strict implication weakening.

## 1. Constant-noise decisional LPN

Fix `m=16n`, `tau=1/8`. Assume that at infinitely many dimensions n
every (nonuniform deterministic) Boolean circuit of size at most
2^(n^gamma), for a fixed gamma>0, has absolute distinguishing advantage
at most 1/4 between the following two distributions on n*m+m bits:

- LPN: uniformly choose a binary m-by-n matrix A and n-bit s, choose
  independent noise e_j each 1 with probability 1/8, and output (A,As xor e);
- uniform: uniformly choose A and an independent m-bit y.

This is a constant-advantage, stretched-exponential, finite-sample
decisional learning parity with noise (LPN) assumption. It uses only
linear many samples and constant noise (no inverse-polynomial noise,
no negligible-advantage security, no auxiliary cryptographic primitive).
For comparison with standard decisional LPN terminology see:
[Quang Dao and Aayush Jain, *Lossy Cryptography from Code-Based Assumptions*,
Definition 4.1](https://eprint.iacr.org/2024/175.pdf) (published version
[Definition 4.1](https://link.springer.com/article/10.1007/s00145-025-09553-6)),
where the distinguishing advantage is the absolute gap between the noisy
linear distribution and independent uniform syndrome, and subexponential
hardness is defined quantitatively. Our fixed uniformly random matrix
specialization is ordinary LPN, not their new dense-sparse assumption.
The recognized conjecture of polynomial LPN hardness is **not sufficient
by this proof**; a fixed stretched-exponential security exponent is required.
We make no empirical claim of consensus on its exact value.

Define one fixed NP language L of (A,y) with the well-formed parameter
length n*(16n)+16n and existential certificate s of n bits:
    L(A,y) iff wt(y xor As) <= 4n.
All grammar, field lengths, matrix multiplication and bit counting are
FP verifiable. This is the literal NP verifier for bounded-distance
decoding with binary matrix, not a promise problem. The sampler S_n
chooses the two distributions with equal probability; its output has
the specified fixed length. Bernoulli(1/8) is exact using three fair
bits per coordinate, and unused coins may be ignored to fix a common
seed length. Thus S_n is a genuine P-sampler of instances, not
an oracle-conditioned sampler.

### Exact false-label bounds

On a planted LPN instance, s certifies L unless the true error weight
W exceeds 4n. Since E[2^W]=(9/8)^(16n), Markov bounds this exception by
    (9/8)^(16n)/2^(4n)=(6561/8192)^(4n)
    <=(5/6)^(4n)<=2^(-n).
The constants are valid since 6*6561 <= 5*8192 and 2*5^4 <= 6^4.
No assumption of independence between candidate witnesses is needed.

For independent uniform y, fix any A and any s. The residual y xor As
is uniform on the m-dimensional binary cube. For m=16n and t=m/4,
    sum_{i=0}^t binom(m,i) <= 3^t (1+1/3)^m,
since (1/3)^i >= (1/3)^t on that range. Hence the Hamming-ball fraction
is <= (16/27)^(4n), and the union over all s of length n (even if they
map to the same syndrome) has probability
    <= 2^n (16/27)^(4n) <= 4^(-n),
by the exact integer inequality 8*16^4 <= 27^4. This bound holds
pointwise for every matrix, irrespective of rank.

For any predictor C of the actual NP language L on S_n, let its two
conditional classification errors be e_P,e_U and mixture error
eta=(e_P+e_U)/2. Write p=Pr[C=1|LPN], u=Pr[C=1|uniform].
The union bound on disagreement with NP semantics yields
    p-u >= 1 - 2^(-n) - 4^(-n) - e_P - e_U
        = 1 - 2^(-n) - 4^(-n) - 2 eta.
For n>=2 this forces p-u>1/4 whenever eta<=1/8. As the hypothesis
excludes even distinguishing advantage greater than 1/4, L(S_n) is
mildly average-hard against every circuit of size 2^(n^gamma)
at the same infinitely many dimensions. The gap is constant, stronger
than the inverse-poly threshold needed in R3413.

### Actual consequence

Apply the verified R3413 external quantitative sampler-to-uniform
NP reduction (globally unique sampler seed, independent witness
isolation and padded pointwise domination), then Li–Oliveira
Theorem 2.7 (hardness amplification), then R2721's actual full
finite-source NW extraction. All input/size exponents remain fixed
positive constants under polynomial padding; thinning an arbitrary
infinite hard set of dimensions does not turn io security into ae.
For every exterior a≥1, choose one exterior b before choosing a proof.
Under the stated decisional LPN hypothesis, the genuine LogLog
worst-case co-nondeterministic versus nondeterministic lower-bound
sentence LB_wst(n^a,n^b,n0) is unprovable in PV1 and even its true
universal-open extension, for every fixed standard n0. The corresponding
average-case lower-bound sentence requiring nonzero mismatch is also
unprovable. This is conditional progress on Oliveira 5.8(a,b);
no assertion of the lower-bound statement's truth/independence without
separate premise, no stronger-theory transfer, no P vs NP independence.
The role of LPN is a concrete source of R3413's abstract average-case
hardness, not a novel cryptographic reduction.

## 2. A worst-case lattice premise, through short integer solutions (SIS)

A familiar alternative is a **quantitative nonuniform worst-case
approximate SIVP hardness assumption**. For fixed sufficiently large
polynomial approximation factor n^K, fixed delta>0, and standard bounded
integer/rational input encoding with polynomial-sized coefficient bits,
assume at infinitely many dimensions n there is no randomized nonuniform
Boolean circuit of size <=2^(n^delta) solving the SIVP_n^K search problem
with probability at least 2/3 on every promised lattice input. The input
size restriction must include the polynomial-sized worst-case input class
for the SIS reduction; merely a uniform-time hypothesis is not enough
to contradict a possibly nonuniform adversary. An analogous quantitative
worst-case GapSVP decisional premise works under its corresponding reduction.
No ordinary polynomial lattice assumption implies this rate.

Use the classical dimension-preserving SIS worst-case-to-average
reduction of Micciancio–Regev,
[*Worst-case to Average-case Reductions Based on Gaussian Measures*](https://cseweb.ucsd.edu/~daniele/papers/Gaussian.html)
([journal DOI](https://doi.org/10.1137/S0097539705447360)),
as stated in the exact integer-parameter form in
[Peikert's *A Decade of Lattice Cryptography*, Theorem 4.1.2](https://web.eecs.umich.edu/~cpeikert/pubs/lattice-survey.pdf).
For m polynomial in n, sufficiently large integer q>=beta*poly(n),
a solver of SIS on random matrices with constant success gives a
randomized polynomial-time oracle reduction solving worst-case SIVP
or GapSVP to within beta*poly(n). The reduction has polynomial overhead,
dimension n, and inverse success dependence. At constant success, the
usual polynomial time reduction preserves a stretched-exponential
circuit bound up to reducing its exponent; the statement here uses a
nonuniform circuit oracle, so each fixed input-size oracle call can be
hardwired. Gaussian randomness is approximated as in that reduction.
The source theorem is not formalized in Lean here.

For explicit dyadic domains choose q=2^ell where ell is a fixed large
integer multiple of ceil(log2(n+2)), m=2n*ell and beta=sqrt(m).
Choose the fixed multiple large enough for the theorem's modulus
condition, and K sufficiently large for its resulting approximation
factor (hardness at the larger approximation factor implies hardness
at the smaller one). The construction uses a uniform n-by-m matrix
A over Z/q and an independent m-bit x, with total uniform input
length N(n)=n*m*ell+m, O(n^2 log^2 n). The function
    f_n(A,x)=(A,Ax mod q)
is a fixed polynomial-time function on actual bitstrings, with q a
power of two and uniquely specified increasing input lengths; define
a uniform arbitrary default for other lengths. It is intentionally
many-to-one. The security of inversion is measured on uniform input
(A,x). In particular, no notion of inversion that must reproduce *the
original* x is used by R3405.

For **every** deterministic inverter I, and every fixed A, at most
q^n original x can be reproduced exactly by I(A,Ax). Indeed each hash
value has at most one selected output x, and each reproduced original
lies in the distinct corresponding fiber. Thus the probability of
reproduction on uniform x is <=q^n/2^m = 2^(-n*ell), regardless of
fiber sizes and even if I has arbitrary advice. Any valid different
preimage x' produces the nonzero integer vector z=x-x' in {-1,0,1}^m
such that Az=0 mod q and ||z||^2<=m. A randomized SIS solver, on A,
chooses x uniformly, runs I(A,Ax), validates its output (including A
if returned), and outputs that difference. Its success is at least
the inversion success minus 2^(-n*ell). This is the standard
compressive hash collision argument (see Peikert §4.1.1, exact
Equation 4.1.1 and pigeonhole observations). It gives quantitative
OWF hardness with e.g. inversion success threshold 1/100 and
stretched-exponential circuit budget 2^(N(n)^gamma) for sufficiently
small fixed gamma>0. Polynomial circuit simulation of the SIS
reduction on same n, and inverse constant success overhead, preserve
a strictly smaller exponent than delta at the hard dimensions.
The worst-case input-size guard above and dimension preservation are
essential for using those infinitely many dimensions.

Thus this concrete worst-case lattice hardness hypothesis implies
R3405's arbitrary OWF sufficient condition, and hence exactly the same
actual PV1/U_FP unprovability for 5.8(a,b). The added premise is a
recognized worst-case problem rather than an abstract distributional
hypothesis, but the path through OWF is known cryptography; no claim
of logically weakening R3405, new lattice reduction, or consensus
on the stretched-exponential nonuniform lattice hypothesis. It
demonstrates an independently meaningful route from worst-case
geometry, distinct from assuming average-case SAT hardness directly.

## 3. Scope and verification

A key quantitative obstacle remains: the real arbitrary KPT proof
operates on LogLog marker and prior physical replies and its
ordinary predictor may have size exp(poly(n)). For polynomial-size
comparison circuit, the hardness parameter M is restricted to
poly(n) in the existing NW construction. Polynomial LPN/SIS/OWF
security cannot pay that extraction; changing the hardness
assumption's name or using a much longer M breaks the target
comparator. Neither this limitation nor the two implications solves
the original ordinary P≠NP nonproof direction.

NamedHardness3421.lean checks finite integral tail/volume constant
inequalities, their power propagation, elementary advantage transfer,
SIS collision mass and compression identity. Eight printed endpoints,
two axiom-free, otherwise ordinary propext/Quot.sound. It does not
formalize probabilistic calculus, the lattice reduction, hardness,
or the full object-theoretic proof extraction.

controls.py performs exact integer binomial tail/volume tests and
literal historical RawParser.verify checks with actual XOR/AND/OR,
cardinality and modular adder constraints for binary LPN and SIS.
Small finite controls are not cryptographic hardness evidence.

Exact final native controls: 64 integer tail/volume scales; 18 actual
historical LPN Val checks (4 accepted), 92,367,360 raw bits. SIS:
3,360 original inputs, 278 exact reproduced originals and 3,082
genuine distinct collisions, exactly 278 nonempty fiber labels across
the sampled matrices; 60 native Val checks over 10,948,608 raw bits.
These validate the respective actual encodings and arithmetic/cardinality
bounds, not the asymptotic hardness hypotheses or object PV derivations.
