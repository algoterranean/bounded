# R3405 — arbitrary quantitative OWF gives the average-case premise for polynomial Oliveira 5.8

This is a conditional **Oliveira 5.8(a,b)** nonprovability improvement,
not a theorem about ordinary D or its negation. Earlier R2721 established
that stretched-exponential strong average-case hardness AH of an
ordinary polynomial-size NP verifier family against deterministic
circuits suffices to exclude proofs of the polynomial-regime original
LogLog worst-case nondeterministic lower-bound sentence, hence the
corresponding average-case lower-bound sentence. R2737 used either
that premise directly or subexponentially secure length-preserving
one-way permutations to obtain AH. We remove **permutation, uniqueness,
regularity and output-density restrictions** on the quantitative OWF.
The new sufficient hypothesis is still much stronger than ordinary OWF
and not proved or consensus-attested. The argument is classical
distributional hardness transfer with explicit nonuniform, pointwise
quantitative parameters, not a new cryptographic primitive.

## 1. Fused Impagliazzo–Levin hashing and witness isolation

Fix a uniform FP map f_n on n-bit seeds, with polynomially bounded
output length m(n); if variable length, use an injective fixed-length
self-delimiting padded output encoding, preserving all inverse sets.
Assume for infinitely many n every Boolean circuit of size at most
2^(n^gamma), for some fixed gamma>0, inverts f_n(U_n) with probability
less than (say) 1/100. A standard stretched-exponential nonuniform
strong OWF security guarantee (e.g. success≤2^(−n^gamma)) implies this.
No injectivity, regularity or near-uniformity of f_n(U_n).

Let y be an actual output, p_y=Pr[f_n(U_n)=y]=N_y/2^n where
N_y=|f_n^{-1}(y)|. Its correct integer k=floor(−log₂ p_y) satisfies

    2^{−k−1}<p_y≤2^{−k},  0≤k≤n.

We will enumerate every k; algorithm never computes p_y. Choose
independent uniformly random affine Boolean hashes h (m input bits,
n+6 output bits) and g (n input bits,n+2 output bits); all their
matrix and offset bits explicitly present. Use first k+6 bits of
h(f_n(r)) and first j=n−k+2 bits of g(r). All pairwise independence
properties hold for these truncations. Set a_prefix=h_{k+6}(y)
and take an independent uniform random suffix of n−k bits, producing
a of fixed length n+6.

Define the NP bit predicate L_n on (k,i,h,g,a,padding), with i∈[0,n):

    exists r∈{0,1}^n:
       h_{k+6}(f_n(r)) = a_prefix AND
       g_j(r)=0^j AND r_i=1.

The predicate uses actual witness r and evaluates f_n and affine
hashes in polynomial time. Invalid k,i codes reject. The fields k,i
have K=ceil(log₂(n+1)), I=ceil(log₂ n) bits. Include an ignored padding
field to a single increasing polynomial length N(n), chosen to fit
all fields and be sufficiently larger than n². If needed define a
single uniform NP language by parsing N(n) uniquely, rejecting other
lengths. The circuit family alternative used by R2737 also suffices.
No exponential table or exact fiber counting is part of this predicate.

For the correct k define survival X=# seeds r in f_n^{-1}(y) with
g_j(r)=0. Its mean lambda=N_y*2^(−j) lies in (1/8,1/4].
Pairwise independence gives E[X(X−1)]≤lambda², so

    Pr[X=1] ≥ E[X]−E[X(X−1)] ≥ lambda−lambda² ≥3/32.

(The pointwise integer inequality x≤1_{x=1}+x(x−1) suffices.)
Independently h hashes every **other** output, so union bound over
the at most 2^n other seeds gives

    Pr[exists r:f_n(r)≠y,
        h_{k+6}(f_n(r))=h_{k+6}(y), g_j(r)=0] ≤
         2^n*2^{−k−6}*2^{−(n−k+2)}=1/256.

No independence among different seeds is used in this latter union.
Thus the GOOD event, exactly one candidate seed in all satisfying
hash equations and it maps to y, has probability ≥23/256 for each
y at its correct k (conservative). On GOOD all n bit queries describe
the **same unique original preimage**, not merely consistent-looking
independent existential bits. This is the fused isolation step.

## 2. Pointwise domination, no many-to-one collision loophole

Suppose a deterministic circuit C of size S decides L_n with uniform
error ≤eta on the **entire fixed-length N-bit cube**. Inverter for
a given y enumerates all k from 0 through n. For each k sample
one pair (h,g) and a random suffix, query C on each i<n using these
same hashes and a. Ignored padding bits sampled uniformly (shared or
independent per bit; marginal is what is needed). Decode n bits as
candidate r, check f_n(r)=y, return first valid answer. If none return
dummy. Actual inversion runtime/circuit overhead poly(n,m) times
S, and coins can be fixed nonuniformly to preserve average success.

Analyze only trial with correct k. The following is an **unnormalized**
restricted measure on GOOD encodings, not a claim of domination of
the unconditional compressed input or uniformity after conditioning.
For a full encoded query q=(k,i,h,g,a,pad), each particular y at its
correct k contributes to its weight in the sum over bit queries
exactly p_y * 2^(−hashLen−(n−k)−padLen) if the prefix matches.
Uniform probability of q is
2^(−K−I−hashLen−(n+6)−padLen). Their ratio is

    p_y * 2^(K+I+k+6) ≤ 2^(K+I+6).

Now when restricted to GOOD, a particular full q can be associated
with at most one output y: hash equations have one seed r globally,
and y=f_n(r) necessarily. Hence no sum over many-to-one y→a collisions
survives in this ratio. This is why the good isolation requirement
includes exclusion of seeds from all other outputs. The full q
includes k and i, and all field bits and random suffix/padding are
charged. Consequently summing over all i and all y, the probability
that GOOD holds and some bit query is erroneous is bounded by the
union sum

    ≤ 2^(K+I+6) * eta.

This already pays the n queries via the I-bit index multiplicity;
no separate hidden factor. Choose eta≤1/(4096*2^(K+I)), so lost mass
≤1/64. Correct k then gives inversion success ≥23/256−1/64=19/256,
greater than 1/100. Earlier k successes only improve this.
No particular y is assumed to have large density, no uniform
sampling of preimages from y, and no biased sampler is exposed
as a terminal predictor input.

This argument is an explicit specialization/fusion of the
Impagliazzo–Levin compression and Ben-David et al. randomized
search-to-decision reduction. See primary [Impagliazzo–Levin,
No Better Ways to Generate Hard NP Instances than Picking Uniformly
at Random, FOCS 1990](https://www.cs.bu.edu/fac/lnd/pdf/samp.pdf);
the exact double-hash construction and density/domination and unique
witness bit reductions are detailed in Bogdanov–Trevisan
[*Average-Case Complexity*, Thms 26,29 and proof, §§4.2,5.1](https://arxiv.org/pdf/cs/0606037).
Our choice j adds isolation (rather than merely ensuring some seed
in y fiber). It gives one NP decision predicate, explicit uniform
length and a direct pointwise nonuniform size-preserving transfer.
We do not claim the qualitative average-case transfer is new.
Liu–Pass CCC 2022 [Thm1.1](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2022.36)
also characterizes ordinary OWFs by mild uniform hardness of a
conditional time-bounded Kolmogorov problem; that theorem's
PPT statement alone does not give our stretched-exponential
nonuniform size/advantage requirement.

## 3. Quantitative implication for actual Oliveira 5.8

Take N(n)=C(n+1)^c of fixed sufficiently large c,C so it is strictly
increasing, fits all fields, and N(n)≥4096*2^(K+I).
Then an N-bit decision circuit with error ≤1/N has eta below the above
threshold. Choose fixed delta>0 small enough that c*delta<gamma
(e.g. gamma/(4c), also <1); a circuit size ≤2^(N^delta) together with
polynomial(n) overhead would be an inverter smaller than 2^(n^gamma)
at every sufficiently large hard n. By contradiction L_n therefore
has uniform error >1/N against all deterministic circuits of size
2^(N^delta), on infinitely many increasing input lengths. The
predicate has one fixed polynomial nondeterministic verifier degree.

Li–Oliveira [arXiv:2305.15235, Theorem 2.7 and Appendix C](https://arxiv.org/pdf/2305.15235)
applies pointwise to a Sigma_i-size source with error at least 1/N
against Sigma_{i−1}^p-oracle comparators. Choose i=1, i.e. deterministic
comparators, with s1(N)=N^a (fixed verifier), s2(N)=floor(2^(N^delta)).
Their l=poly(N) and positive constant gamma_LO give a fixed-polynomial
NP circuit family at length l, with agreement at most
1/2+1/s2(l^gamma_LO)^gamma_LO against deterministic comparator
size at most s2(l^gamma_LO)^gamma_LO (up to integer rounding).
Taking a smaller constant beta>0 than gamma_LO*delta yields the
AH stretched-exponential family of R2721 on infinitely many lengths.
No additional regularity, OWP or sampling premise. The amplified
family may be nonuniform; earlier R2737 explicitly establishes
that the R2721 chosen-comparator construction uses only one fixed
polynomial verifier-size exponent, so nonuniform family suffices.
No need for amplification algorithm to be verified in PV.

Apply the earlier R2721/R2737 exact parameter choice: for every fixed
exterior a, choose sufficiently large c' before the proof so
c'*beta > a+2 in the NW design, hence one fixed exterior b. The
actual LogLog sentence
    ∀ n∈LogLog, n≥n0 ∃C∈coNSIZE[n^a] ∀D∈NSIZE[n^b] ∃x:C(x)≠D(x)
is unprovable in PV1 (indeed its true universal-open extension).
Corresponding nonzero average-case lower-bound sentence is also
unprovable by worst-case implication. This is precisely the earlier
conditional R2721 theorem with a stronger implication for its
hardness premise, not an unconditional solution of Oliveira Open
Problem5.8(a,b), and not a theorem of conventional P≠NP unprovability.
For actual truth/independence of that circuit LB sentence, the
separate all-large nonuniform coNP hardness premise from R2737
(e.g. NP⊄i.o.-coNP/poly) remains needed; OWF alone does not supply it.
No claim P≠NP, ordinary polynomial-security OWF, or PH noncollapse
implies the numerical subexp hypothesis. No claim strict logical
separation from existence of subexp-secure OWP; removing the
permutation restriction is useful but may be comparable in unknown ways.

## Verification scope

HashLift3405.lean checks finite moment inequality/sum, dyadic
domination multiplication, the explicit survival margin
(23/256−1/64=19/256), and exact bit list recovery; five clean Lean
4.26 declarations, one axiom-free; no sorryAx. Asymptotic LO theorem
and IL-style hash probability argument external; not a complete
object arithmetic formalization. controls.py checks finite explicit
affine hashes on many-to-one AND/XOR maps, actual native raw CNF
Val for the hash bit predicate via exact gate witness lifting.
No claim that toy maps are secure, no public push.

Native stdout: 19,500 hash trials, 4,502 globally unique good
encodings and matching disjointness checks, 21,649 actual bit recovery
checks, 780 actual raw Val comparisons, 10,592,694 raw encoded bits.
Ordinary polynomial-security OWF yields only polynomial-size
heuristic hardness via this transfer; the R2721 LogLog KPT slicing
predictor has size 2^{O(n^a log n+n)}. Taking the primitive input
exponential in n merely to make that predictor polynomial in the
primitive security parameter would make the comparison circuit
superpolynomial in n. Thus the quantitative subexp restriction is
not silently removed.
