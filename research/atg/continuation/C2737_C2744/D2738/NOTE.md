# D2738 — mutual information obstruction on real native circuit proof production

BRCP and every variant remain paused. This cycle makes the
previous direct D2722/D2730 proof-source obstruction sharper
and supplies an actual raw-CNF/ordinary-EF proof target for
the original packed NAND range-avoidance mechanism. It is
not an additional premise or a certificate-coverage strategy.

## 1. Information theorem for both signs of a proof-producing source

Recall the actual D2626 paid prefix map (T(c)), with
(N) circuit inputs, (G=N^k) NAND gates,
(M=NG) prefix bits, width (w=mathrm{size}(N+G)),
and literal cap (B=2Gw) description bits. The total map
includes malformed codes (unavailable references read zero).
There are at most (2^B) outputs. For sufficiently large fixed
(k), ordinary cryptographic OWFs imply a fixed FP code
sampler whose actual legal (T(c_K)) outputs are
computationally indistinguishable from independent uniform
(M)-bit tables, while the latter are in the entire actual
image with probability at most (2^{B-M}). This is the exact
D2722 HILL/GGM trace construction, including real legal first
zero replies (c'_K) carrying the key in dead selector fields.

We strengthen D2730's Shannon entropy bound. Let (Y,Z)
be a joint pair of finite random variables, where (Y)
is a proposed actual target table and (Z) is a proof,
coded proof prefix, source/history sketch, or other explicit
hint of polynomial physical bit length. A fixed polynomial-time
checker/decoder (V(Y,Z)) may be randomized (include its
independent coins in the probability space). Let
(epsilon=Pr_{(Y,Z)}[V(Y,Z)=1]). Define
(q=Pr_{Y',Z'}[V(Y',Z')=1]) with **independent marginal
samples** (Y',Z'). Then in bits
[
  I(Y;Z)=D_2(P_{Y,Z}Vert P_Y P_Z)
     ge d_2(epsilonVert q)
     ge epsilonlog_2(1/q)-h_2(epsilon).
]
If the checker has independent coins, tensor both distributions
with the same coin law; their KL divergence is unchanged.
The first inequality is the elementary log-sum inequality
grouped by checker acceptance/rejection. In detail for
an event E, (sum_{iin E} p_ilog(p_i/q_i)
ge p(E)log(p(E)/q(E))), by convexity of
(ulog u) with weights (q_i/q(E)); apply again to its
complement. Zero terms use their continuous limit and any
positive joint weight has positive marginal product weight.
The second inequality drops the nonnegative contribution
((1-epsilon)log_2(1/(1-q))). This is mutual information,
not total entropy of the hint. It charges only correlation
with (Y), so adding independent high-entropy random padding
to a sketch or proof does not hide a low-information interface.

**Positive-image decoder.** Let (Y=T(c_K)) be actual
PRF-compiled target from the two-round source, and let (Z)
be any correlated, possibly randomized, proof-history hint.
Success means the decoder returns a capped packed code (c)
and the actual evaluator verifies (T(c)=Y); an allegedly
equivalent syntactic proof label without the actual code check
does not count. Assume an independent sample of the marginal
law of (Z) is obtainable in uniform PPT (e.g. compute a
randomized FP sketch of a freshly sampled legal first reply).
The checker with this independent sample is a PPT PRF
distinguisher: on uniform random tables it accepts at most
(2^{B-M}), and on PRF tables it accepts with probability
(q). Thus under OWF, (q) is negligible.

**Negative-image proof, including ordinary EF.** Let (Y)
be uniform over all (M)-bit tables. Let (Z) be any
correlated proof word/hint and (V) be an ordinary
polynomial-time verifier **sound for exclusion from the
actual literal image** (sound only against the legal
sub-image is already sufficient). For example (V)
can reconstruct the omission CNF below and check a
literal ordinary EF refutation. The original proof producer
need not be efficient, and may select arbitrarily complex
proofs subject to the polynomial hint length and polynomial
checker bound. Suppose its *marginal* hint distribution
can be sampled in uniform PPT. Feed an independently sampled
hint to the checker with the challenge table. A PRF table
always has a legal preimage, so its negative check cannot
accept. The independent verifier on uniform tables accepts
with probability (q), which again must be negligible
under OWF. This proof uses no assumption that the original
proof assignment is samplable given (Y).

In either sign, for any fixed algorithms, on every subsequence
of lengths with (epsilon_Nge c>0), the inequality forces
[
  I(Y;Z)/log Nlongrightarrowinfty.
]
More generally if (epsilon_Nge N^{-a}) for fixed (a)
on the subsequence, use
(h_2(epsilon_N)leepsilon_N(log_2(1/epsilon_N)+
log_2 e)) and arbitrary polynomial rate in the negligible
bound to obtain (I/(epsilon_Nlog N)	oinfty).
For an explicitly subexponentially secure PRF with all
polynomial distinguishers bounded by (2^{-N^delta}),
the same gives (Igeepsilon_N(N^delta-O(1))-
h_2(epsilon_N)) provided (delta<k+1), so random-table
image density is much smaller. No such quantitative
security follows from ordinary OWF.

**Nonuniform version without independent sampling.** If the
underlying PRF is secure against nonuniform P-size circuits
(not just uniform PPT), a marginal hint need not be sampled
efficiently at all. A nonnegligible independent success (q)
implies some fixed hint value (z_N) gives at least (q)
checker success on the target marginal. Hardwire (z_N) at
each length; polynomial bit length pays this advice and
verification. The same distinguishing contradiction applies.
In particular for the negative proof checker, each individual
fixed polynomial-length hint must certify only a negligible
fraction of uniform table targets, uniformly over such hints
for one fixed polynomial length bound. Thus a polynomial
menu of arbitrary fixed proof hints (including uncomputable
advice) cannot achieve constant coverage. This is a finite
natural-property barrier with an information lower bound,
not a proof length lower bound of arbitrary magnitude.

These results concern descriptors/decoders that must work on
a non-negligible distribution of real uniform or PRF targets.
They do NOT show a proof source cannot output one explicit
rare hard table, do not preclude long-input-instance proofs
carrying substantial target information, and do not rule
out a KPT teacher retaining the full key or choosing one easy
first reply. An arbitrary source may exploit source-dependent
auxiliary facts; the independent-sample test cannot recover
correlated public side inputs for free. Hence this new
quantitative obstruction neither proves arbitrary KPT nonproof
nor replaces original 5.3/5.8 witnessing. It is a direct
necessary condition for a hypothetical low-information
proof-production or source-normalization mechanism on the
actual historical generator.

## 2. The actual proof-producing omission formula

For arbitrary paid (N,G,M,y), let (F_y) be the following
CNF with the (B=2Gw) literal code bits as shared input
variables and all deterministic local boundaries as Tseitin
extension variables. A fixed true variable is enforced by a
unit clause, and signed negation of it is false.

For every gate row (j<G), each of the two actual packed
parent fields, and every possible *earlier* wire index
(a<N+j), construct an indicator that the exact field equals
the (w)-bit representation of (a). The indicator is the
conjunction of its signed code bits, with correct little-endian
field offsets. All assignments that encode unavailable or
out-of-bound references activate no such indicator.

For every physical assignment (x<M), initialize the (N)
input wires to its literal low bits (higher bits absent).
At row (j), the two selected values are ORs over
earlier-wire truth times the appropriate equality indicator.
Each OR uses ordinary signed AND gates only. This computes
the actual numeric parent's bit, including zero for unavailable
references, because the original numeric gate state at
stage (j) is strictly less than (2^{N+j}).
Append NAND of these two values. Finish with a unit
clause requiring the final output equal the designated bit
of (y). Tseitin clauses enforce each fresh AND gate
(z=a\wedge b) by exactly
((\neg z\lor a),(\neg z\lor b),(z\lor\neg a\lor\neg b));
negations and simplified constants use signed existing literals.

There are (O(G(N+G)w)) selector gates and
(O(MG(N+G))) per-assignment gates. The code bits and all
local states are physically paid; even the original raw
unary literal-name grammar has polynomial total length.
The construction runs in ordinary FP with fixed (k);
no truth-table enumeration over code assignments is used to
construct (F_y). All input and target widths are explicit.

For any packed code (c<2^B), induction in topological gate
order yields the unique satisfying extension of the code
bits through the deterministic AND clauses and true unit,
before imposing the target-output unit clauses. The exact
literal gate-mux semantics agrees with the historical numeric
state, including malformed unavailable references. The final
units are satisfied iff (T(c)=y). Conversely every satisfying
assignment determines one capped code and is constrained to
that same deterministic local-state extension, so implies
(T(c)=y). Therefore
[
   F_y	ext{ satisfiable} iff y\in\operatorname{Im}(T).
]
An ordinary EF proof of (\neg F_y) is a genuine sound
negative certificate. The exact marked grammar is the prior
D2538 explicit EF system with fully checked original byte
checker soundness in R2561 (not merely the earlier R2545
decoded checker). This lets us instantiate section 1 with an
actual conventional proof syntax and not just an abstract
hypothetical verifier. The complete standard construction
argument is mathematical; our new Lean module verifies
the literal gate/mux kernels, not all the new Python
CNF compiler loops or an object theorem in bare PV.

## 3. Actual finite proof artifact and controls

`omission.py` implements the marker-preserving raw CNF
producer described above, using the exact historical three-bit
tokens and one-based named literals. For the tiny but genuine
expanding map (N=5,G=1,M=8,B=6), every possible target and
literal code is independently evaluated: **16,384 pairs**,
including malformed codes; 64 positive pairs and exactly 7
image words. The selected omitted table is (y=1) (row zero
true, other seven false). Every individual target bit is
attained by at least one actual code, so omission requires
joint consistency rather than a single impossible row.

The actual (F_y) contains 44 variables, 120 clauses and
17,932 marked raw logical bytes. To prove unsatisfiability
in this small fixture only, enumerate all 64 code assignments.
For each, deterministic unit propagation through the Tseitin
gates finds a target conflict; derive the blocking clause by
RUP and then resolve the complete binary tree to the empty
clause. The prior R2537 RUP expansion yields 273 explicit
native ER records in 18,341 marked logical bytes. This proof
producer is **exponential in (B)**, not a claimed polynomial
producer for arbitrary target omissions. The prior D2538
actual formula-line conversion emits an ordinary EF proof
of 970,987 marked logical bytes (gzip archived).
Independent Python checkers accept both; substitution of a
positive target and last-byte truncation are rejected.

The unchanged original R2545 Lean native executable was
freshly compiled and independently accepts this exact EF
stream: 3,734 arena nodes, 7,985 proof lines, 1 extension,
2,722,213 expanded formula-tree cost. It rejects the positive
target raw word and truncated proof. The source and artifacts
are sealed separately; the proof checker is not part of the
producer's trust base. Prior R2561 has the complete ambient
byte-checker soundness theorem for this grammar.

`LiteralMux2738.lean` checks five clean declarations:
actual AND-CNF gate equivalence (axiom-free); earlier-index
selector readout equality; actual total numeric mux readout
including unavailable references; actual NAND output with
literal field selectors; and the sound-proof rejection
of all true sampled native-image targets. No sorryAx or
extra axioms. This checks the actual formed D2626 semantic
gate kernel and soundness condition, not the full compiler
or cryptographic/log-sum theorem in Lean. The continuous
finite information inequality in section 1 is an external
elementary mathematical argument.

## Primary references and replication

- D2722 and D2730, historical actual packed source and FP/OWF
  derivation (same sources, actual formed evaluator).
- Håstad, Impagliazzo, Levin, Luby,
  *A Pseudorandom Generator from any One-way Function*,
  https://doi.org/10.1137/S0097539793244708 .
- Goldreich, Goldwasser, Micali, *How to Construct Random
  Functions*, https://www.wisdom.weizmann.ac.il/~oded/X/ggm.pdf .
- Oliveira survey, https://arxiv.org/html/2504.04416v1,
  Theorem 5.16 for original range-avoidance proof mechanism.
- R2537/D2538 native ER and explicit EF conversion; R2545
  original byte checker and R2561 its complete ambient
  soundness theorem, actual existing repository files.

Replay Python with `python omission.py`; replay Lean module
with exact D2730/D2722 prerequisite OLeans and historical
Lean 4.26.0 + Mathlib paths. For independent native EF
artifact replay compile R2545/EFNative2545.lean exactly as
its replay.sh (lean -c, leanc -O2), decompress the gzip
proof and pass raw/proof paths. No GitHub push.
