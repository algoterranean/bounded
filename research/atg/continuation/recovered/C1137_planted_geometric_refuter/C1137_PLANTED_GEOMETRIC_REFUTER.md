# Cycle 1137 — planted ATG witnesses and the limit of the refuter route

27 December 2026. Patrick's focus is the conventional P vs NP
independence question, using ATG only where it materially contributes.
This cycle proves a useful **negative conditional theorem for our
true-universal fixed-clock independence strategy**: earlier rank-one
short-kernel geometry gives efficiently planted hard satisfiable
instances, and under explicit standard-type lattice hardness and
derandomization assumptions these yield total deterministic
witnessed SAT refuters. We also obtain an oracle-world barrier
using random permutations. These results identify where the
geometry helps and why it does not yet imply conventional independence.

## 1. Target and prior outcomes

For standard fixed s≥2, let L_s be the quantifier-free characteristic
presentation of the exact native fixed-degree **positive search
lower bound**. Its witness for a legal candidate e is a marked raw
CNF F and genuine satisfying assignment a on which e fails to
produce a verified assignment by the inclusive (|F|+2)^s clock.
The relevant native failure records can be generated in polynomial
time at fixed s (C1128–1130). Let U be all true universal LPV
sentences in the ordinary standard structure. C1135 showed
U ⊢ L_s iff there is a total witnessed FP refuter. C1136
distinguished this from bare PV1, whose proof requires
a **provably correct** refuter. Under P≠NP, nonproof in bare PV1
for one s suffices through the mathematical C1130 model
bridge to conventional SAT decision independence of T2,
with the source-calculus interpretation caveat.

Crucially, constructing a total refuter works in the OPPOSITE
direction from the U-nonproof strategy. We do not promote it into
a proof of conventional P≠NP in bare PV1. This cycle's geometry
supports a concrete conditional obstruction, not an independence
claim in the wrong direction.

## 2. Reuse the actual ATG short kernel relation

Use the geometric relation developed in C1094–1097, not a new
generic tensor description. Given q odd prime, a dense matrix
A∈F_q^{n×m}, and coordinate order (0,z_i,t_i,u_i), the certificate
W is a (3m+1)×(3m+1) symmetric residue matrix satisfying

    W00=1;
    Wij=Wi0 W0j (mod q);
    W0,t_i=Wz_i,z_i;   Wt_i,z_i=W0,z_i;
    Σ_i A_ri W0,z_i=0   for every row r;
    Σ_i Wz_i,u_i=1.

Reading v=W0,* gives W=v vᵀ. Since W0,t_i=z_i² and
W t_i,z_i = t_i z_i = z_i, over a prime field z_i³=z_i,
hence z_i∈{-1,0,1}. The last equation implies z≠0.
The signed extraction gives a nonzero integral short vector
satisfying Az≡0 mod q and ||z||²≤m, exactly as in C1097's
formed verifier. No prime-field implication is made for
a composite modulus. If q=3 this ternary restriction does
not give a hard SIS instance; test controls with small q
are purely algebraic checks.

Conversely any known nonzero binary z in the kernel gives
a planted geometric solution: set t_i=z_i², choose j with
z_j=1, set u_j=1, others zero, and W=(1,z,t,u)(1,z,t,u)ᵀ.
This exact polynomial-size witness constructor is the
ATG interface we exploit.

### Literal CNF compiler

The accompanying Python compiler uses explicit one-hot q-residue
cells for every W_ij; each cell has exactly one selected residue.
For multiplication C=A·B it emits all clauses

    ¬A_a ∨ ¬B_b ∨ C_{ab mod q},

for a,b∈F_q. Equalities are coordinatewise bit implications.
It implements both rank and chart equations above, and each
weighted modular sum uses a row of one-hot prefix accumulators
with clauses for a deterministic modular update:

    ¬P_a ∨ ¬Z_b ∨ P'_{a+c b mod q}.

The start is forced to zero and the terminal to zero or one
as required. Exactly-one cells ensure every satisfying
assignment yields a literal W obeying all displayed equations;
conversely given W, set the cells and the uniquely determined
prefix accumulators. Thus the planted rank witness extends
to an actual SAT assignment and a solver's successful output
projects to an ordinary SIS solution. With q polynomial in
the security parameter this is polynomial-sized; the original
raw CNF grammar uses unary variable indices, which adds a
fixed polynomial overhead. We replay that raw encoding and
native verifier on a small example. The code is not a claim
that an arbitrary NP-to-tensor translation supplies hardness:
hardness and known witness originate in the specific
rank-one short-kernel structure.

## 3. Statistical indistinguishability of planted matrices

Let A be a uniformly random n×m matrix over a prime field.
Write Z={0,1}^m\{0}, N=2^m−1, R=q^n. Define C(A) to be the
number of nonzero binary vectors z with Az=0.

For each z∈Z, a uniform A satisfies Az=0 with probability 1/R.
Moreover if z,z' are distinct and nonzero binary vectors, they
are linearly independent over F_q. Constructively, pick i with
z_i=1. If z'_i=0, choose j with z'_j=1; else choose j where
z_j≠z'_j. The 2×2 minor at i,j is ±1. Thus the pair of linear
constraints are independent in every row and both hold with
probability exactly 1/R². Consequently

    μ = E[C] = N/R,
    E[C²] = N/R + N(N−1)/R²,
    Var(C) = μ(1−1/R).

Now define planted distribution P: sample z uniformly from Z;
choose each row of A independently uniformly subject to
a·z=0. Implement this explicitly using a pivot j with z_j=1,
sampling all other row coordinates and setting the pivot
coordinate to minus their weighted sum. This gives an
efficiently constructible A and known rank-one witness.

Let U_A denote uniform A. The likelihood ratio is

    P(A)/U_A(A) = C(A)/μ.

Hence

    TV(P,U_A) = E_U |C/μ−1| / 2
              ≤ sqrt(Var(C))/(2μ)
              ≤ 1/(2 sqrt(μ)).

If m≥ceil(n log₂(q))+2λ+1, then N/R≥2^{2λ} and
TV≤2^{−λ−1}. This is a second-moment/leftover-hashing-type
argument, rather than an assumption that the planted
distribution is automatically uniform. Pairwise
independence uses binary vectors; allowing all ternary
vectors without eliminating scalar duplicates destroys
this particular second-moment identity.

For a worst-case polynomial random-bit sampler, handle z=0
by substituting e1 (statistical loss ≤2^{-m}); draw each
residue with bounded rejection sampling from ceil(log₂ q)
random bits, repeating n times and using zero fallback on
exhaustion. Each draw differs by at most 2^{-n} from uniform,
and n(m−1) draws give loss at most n(m−1)2^{-n}. Every output
still obeys the planted equations by construction.
Thus the bounded sampler differs negligibly from uniform A
for polynomial m and growing λ, e.g. λ=n.

## 4. ATG produces witnessed refuters under lattice hardness:
the direction is negative for U-independence

Fix a polynomially computational parameter family of growing
odd prime q=q(n)≥5 and m=m(n)≥ceil(n log₂ q)+2n+1,
and take norm bound sqrt(m). The assumptions below are
explicit and not asserted to hold by the preceding algebra:

H_SIS. For each fixed C, no size n^C Boolean circuit finds
a nonzero integer vector x with Ax≡0 mod q and
||x||≤sqrt(m) on ≥1/4 of uniformly random A for all
sufficiently large n. More precisely, for every C all
such circuits have success <1/4 on every sufficiently
large n. This is a nonuniform average-case SIS hardness
assumption for the specified parameter family, stronger
than a purely uniform hardness statement. It can be
replaced by the analogous hardness for literal ternary
kernel output. We do not claim hardness for every
parameter family or small q.

H_PRG. For each fixed polynomial bit-output length and
circuit-size bound, a uniformly polynomial-time generator
with O(log n) seed bits fools all circuits of that size to
additive error ≤1/8 for all sufficiently large n. Usual
almost-everywhere exponential circuit hardness of a
function in E is a sufficient standard hardness-randomness
hypothesis by Impagliazzo–Wigderson. We state the exact
generator property to avoid deriving it from the weaker
hypothesis P≠NP. No ETH assumption is used.

**Theorem A.** Under H_SIS, for each fixed s there is an
expected-polynomial-time randomized total witnessed refuter
for L_s. Under H_SIS and H_PRG there is a deterministic
total FP witnessed refuter for every fixed standard s.
Consequently U proves L_s for every fixed s under these
two assumptions; they cannot be used to establish
U-nonproof by the no-witnessed-refuter criterion.

Proof. For candidate native code e of length M choose
security parameter n=max(M,N_s) for an appropriate fixed
threshold N_s. Check illegal code and return the fixed
certificate directly. Sample a planted matrix and rank
certificate using §3. Compile F_A and its known satisfying
assignment as in §2. Simulate e under its exact s-clock
and validate its returned output. If invalid, stop and
return the planted F_A,a and fixed-s native failure data.

For each fixed n,e with |e|≤n, the map A↦solver-output↦
signed short-kernel vector (with fixed dummy failure)
is represented by a Boolean circuit of size n^{C_s},
since all encoding, clock simulation, validity checking,
and projection are polynomial in n with a fixed
degree independent of the candidate. If e succeeds
on the sampled formula it gives a genuine SIS solution;
on uniformly random A, H_SIS bounds success <1/4.
The planted distribution is negligibly close to uniform,
so for sufficiently large n the failure probability
on planted F_A exceeds 1/2, uniformly over all codes
of length≤n. Repetition until failure therefore has
expected ≤2 trials, and only verified certificates are
returned. This is a genuine total randomized search
algorithm with polynomial expected time, not random
unverified counterexamples.

Under H_PRG the predicate that e succeeds on the
planted sampler's random tape is itself a fixed
polynomial-size Boolean circuit with e hardwired
(including the bounded sampling, CNF generation and
clock simulation). If it accepted every PRG seed,
success mass would be 1, contradicting the actual
success mass <1/2 plus ≤1/8 error. Enumerate all
polynomially many seeds; one gives a real, checked
failure. Each planted output includes a valid
known assignment independently of e. This is one total
deterministic FP function of the native code (for each
fixed s), with polynomial-size output certificate.
The random sampler's row-by-row finite construction
and the PRG search both run polynomial time in M.
The fixed threshold covers all small codes; no
test for the cryptographic assumptions is part of the
algorithm.

By C1135/Herbrand converse the standard-true universal
correctness sentence of this refuter belongs to U.
Hence U ⊢ L_s for every *external fixed* s. This does
NOT show that correctness is provable in bare PV1, nor
turn the infinitely many fixed-s results into the
conventional quantified D or ¬D. It also does not rule out
independence in PV1 by other nonrelativizing arguments.

This construction exploits the actual geometric certificate
and the nearly-uniform distribution of planted rank-one
solutions; it does not solve SIS, prove its hardness, or
assume a generic SAT encoding resolves the independence
question. The earlier conditional independence of the
geometric totality sentence under SIS hardness is a
different target. The present result explains why simply
reusing that hardness to establish SAT fixed-clock
nonproof over U has the wrong direction under a strong
derandomization premise: it supplies the very refuter
whose absence that route needs.

## 5. Ordinary inversion hardness gives a separate conditional obstruction

For comparison, let G_n:{0,1}^n→{0,1}^{poly(n)} be a uniformly
FP map. Suppose for some fixed δ>0 every sufficiently large
n requires circuits of size ≥2^{δ n} for inversion on
every image point (a valid preimage, not necessarily the
original). This is an explicit almost-everywhere exponential
worst-case inversion lower bound, much stronger than
mere one-wayness.

Then even without H_PRG one can construct a total FP
refuter for each fixed s. For code length M choose
n=C ceil(log₂(M+2)) with C sufficiently large and a
fixed additive threshold. Enumerate every x∈{0,1}^n,
compute y=G_n(x), and construct a polynomial-size SAT
formula for G_n(z)=y with witnessed assignment x and
computation bits. Run e within degree s. If e succeeds
on all such formulas, a single circuit hardwiring e
inverts all y in the image. Its size is polynomial
in M and n (the simulation universal circuit size is
a fixed power of M+L+(L+2)^s+2, where L≤poly(n)).
For large M this is at most (M+2)^D for some fixed D.
Choose Cδ>D+1. The circuit contradicts inversion
hardness. Thus enumeration finds a checked failure.
There are ≤[2(M+2)]^C trials, all polynomial cost.
This same proof gives U-provability of every fixed L_s;
it does not require SIS or TFNP collapse.

The explicit inversion theorem is a simple special case
of the constructive-SAT-error literature. Pich–Santhanam
already derive efficient circuit error witnesses from
ordinary OWFs and E hardness using a derandomized
inversion challenge, [Towards P≠NP from Extended Frege
Lower Bounds](https://arxiv.org/abs/2312.08163), esp.
Lemma 2. The ATG refinement above is the direct planted
normalized short-kernel analogue; no claim that we
discovered the general method.

The parameter distinction matters for applying the
exhaustive seed variant to ATG. A matrix sampler often
uses Θ(nm log q) random bits, whereas typical lattice
security is parameterized by n, not by that entire
seed length. An exponential-in-dimension lower bound
need not be exponential in seed length. Shortening
the sampler seed without a justified PRG or a proven
hard explicit matrix family does not preserve the
hardness claim. This is why §4 uses statistical planting
plus derandomization rather than asserting direct
enumeration of a short seed for general SIS.

## 6. An oracle barrier to deriving U-nonproof from P≠NP alone

Consider an oracle family of independent uniform random
permutations P_n on K=2^n points, accessible in the
forward direction only. It may be encoded as a set oracle
using bit queries (give algorithms the stronger whole
evaluation access for the probability bound).
Relativize the SAT problem to oracle circuits with
polynomially many oracle gates; inversion challenge
F_y is the oracle circuit P_n(x)=y, of description
length poly(n), with witness P_n^{-1}(y).
This is **oracle-circuit SAT**, not ordinary native CNF.
We consider the corresponding fixed-degree oracle-search
failure predicates L_s^O and true universal oracle-PV
theory U^O, where fixed clock simulation and checking
are FP^O.

**Finite inversion lemma.** Fix a deterministic machine
with arbitrary fixed other oracle slices, and suppose its
on-input inversion procedure makes ≤Q forward queries
per target y. Let

    r=floor(K/(2(Q+1))).

Sequentially choose y not belonging to the range of any
previously exposed target-permutation pairs. Run the
procedure and reveal every query plus one final query
checking its guessed preimage. After j<r successful
tests, at most j(Q+1) pairs have been exposed. Conditional
on the exact revealed transcript, all unused pairs are
still a uniform permutation of remaining points.
For the next unexposed target y, at most Q query
discoveries and one guess can find its inverse.
By deferred decisions the conditional probability of
success is at most (Q+1)/(K−j(Q+1))≤2(Q+1)/K.
This holds even if the solver makes arbitrary adaptive
queries to other lengths, which were conditioned on
first and are independent of P_n. The selected y
depends on the previous transcript only. Thus

    Pr[procedure inverts every y]
      ≤ (2(Q+1)/K)^r.

This uses exact per-run success including guesses,
not independence of overlapping search runs.

For all native oracle codes of length ≤M take
n=ceil(2 log₂(M+2)) (any fixed larger multiplier also
works). The oracle inversion challenge length is
poly(n), hence any fixed-degree s search candidate
makes Q≤poly(n) oracle queries during its capped run,
including access to the verifier. Conditional on all
other slices, the bound applies to each encoded code.
For sufficiently large M, K≥(M+2)², r≥3M+2,
and 2(Q+1)/K≤1/2. There are fewer than 2^{M+1}
codes of length≤M. The union-bound probability that
any one solves every challenge at that length is
≤2^{M+1−r}≤2^{-2M−1}, summable over M.
The first Borel–Cantelli lemma therefore shows
that almost surely, for every fixed s, all sufficiently
large M have no such successful code. Countably
intersect over s. No independence of events at
different M is needed.

Fix a realized good oracle. For each fixed s the
deterministic refuter has a finite threshold M_s.
Given e, use M=max(|e|,M_s), n as above, enumerate
every x∈{0,1}^n, query P_n(x)=y, and test e on F_y
with exact clock and verifier. At least one of these
trials is a valid witnessed failure. The known x
is a witness, and the enumeration is polynomial
in M (2^n<2(M+2)²). The threshold is a fixed oracle-
and s-dependent constant; no uniform computability
of thresholds across all s is required. Thus there
exists a total deterministic FP^O witnessed refuter
for each fixed s, with polynomial witness size.

If P^O=NP^O, the standard SAT self-reduction for
oracle-circuit SAT yields some uniform FP^O search
solver. It fits some fixed polynomial clock after
adjusting a constant exponent, contradicting the
above family of refuters. Hence almost surely

    P^O ≠ NP^O   and   U^O ⊢ L_s^O for every fixed s.

This is an actual **relativization barrier for the exact
true-universal fixed-clock no-refuter route**: a proof
that derives U^O ⊬ L_s^O solely from P^O≠NP^O for all
oracles cannot work. It does not imply that bare
PV1^O proves these statements without oracle-specific
true universal assumptions, and it is not an oracle
counterexample to every possible independence proof.
One must not identify oracle-circuit SAT with
unrelativized ordinary CNF. The bookkeeping builds
on classical random-permutation inversion bounds
(e.g. Gennaro–Trevisan below); novelty of this
particular refuter formulation has not been established.

## 7. Sources and verification

Earlier project checkpoints: C1094 rank-one short kernel
chart, C1095–1097 signed extraction and formed verifier;
C1130 fixed-clock native wrapper; C1134–1136 cut, TFNP
and proof-correctness criteria.

Primary external:
- [Micciancio–Regev, Worst-case to Average-case
  Reductions based on Gaussian Measures]
  (https://cims.nyu.edu/~regev/papers/average.pdf).
  This supplies background on SIS, not unconditional
  confirmation of our explicit H_SIS parameters/security.
- [Impagliazzo–Wigderson, P=BPP unless E has
  Subexponential Circuits]
  (https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/IW97/proc.pdf).
- [Pich–Santhanam, Towards P≠NP from Extended Frege
  Lower Bounds](https://arxiv.org/abs/2312.08163).
- [Gennaro–Trevisan, Lower Bounds on the Efficiency
  of Generic Cryptographic Constructions]
  (https://lucatrevisan.github.io/pubs/gt00.pdf).
- [Random Permutations in Computational Complexity]
  (https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/html/LIPIcs.MFCS.2025.58/LIPIcs.MFCS.2025.58.html).
  The general random-permutation separation is known.
  The all-code witnessed-refuter consequence is the
  specific additional result examined here.

Lean 4.26.0: 17 audited lemmas, no sorryAx. Binary
pivot independence, second-moment algebra, rank normalization,
signed-chart/binary identities, oracle exposure and union
bound inequalities, enumeration and circuit simulation
size bounds. The Lean code checks discrete components,
not full probability distributions, SIS assumptions,
derandomization, oracle Łoś, or native PV object-theory proofs.

Python: 822,419 finite controls. Exact small planted
matrix distributions/TV and pairwise counts, 759,232
positive/negative geometric CNF clause controls, one
actual literal raw verifier test, all 8! permutations
for a small adaptive inversion-strategy check, and
20,000 scale inequalities. The finite Python run is
not evidence for SIS hardness or a real oracle
complexity separation; the proofs above establish the
stated mathematical implications.

## 8. Decision on the research program

The geometric result is relevant, but its direction is
clear: under strong conventional lattice hardness plus
plausible derandomization, a total witnessed refuter
**exists**, so the true-universal fixed-clock route
fails. Even in a random-permutation oracle world with
P≠NP that route fails. Neither addresses bare PV1
obstructing the correctness proof of every possible
refuter. Therefore the target should now be the
implementation-independent bare-PV1 proof problem
of C1136, or a direct non-full-model construction
using non-universal information. A useful next
investigation would be whether the rank-one
certificate geometry yields a genuine lower bound
against the canonical quantified refuter proofs
rather than a generic witness encoding; if this
cannot be justified, do not force it. In particular,
hardness of finding a geometric witness is not
automatically hardness of finding a SAT solver
counterexample. The two search interfaces have
opposite computational uses as §4 demonstrates.
No conventional P vs NP independence theorem under
P≠NP alone is claimed; no public repository update.
