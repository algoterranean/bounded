# D2722 — cryptographic natural-property obstruction for the literal paid NAND source

User has paused BRCP and its variants. This note addresses the actual
D2626 circuit-prefix dWPHP proof source, not witness-saturation
catalogues, support assumptions, or proposed substitutes for BRCP.

## 1. Exact native map and cryptographic embedding

Let (N) be the number of circuit input vertices, (G=N^k) the
gate count for a fixed exterior exponent, (M=NG) the paid prefix
length, and (w=mathrm{size}(N+G)). The map (T_{N,k}) sends a
literal packed (2Gw)-bit code to the first (M) output values of
the D2626 historical formed Code4 `prefixCode`. This is the actual
same map including malformed descriptions; legal descriptions are
a subset. Inputs are the binary integers (0,ldots,M-1).
For sufficiently large (N), (Mle2^N) and
[
  Pr_{Yleftarrow{0,1}^{M}}[Yinoperatorname{Im}T_{N,k}]
  le 2^{2Gw-M}le 2^{-M/2}.
]
Indeed (2w/N	o0), so (2Gwle M/2) eventually. The probability
uses exact numeric codes (all malformed code included), not
a count of distinct circuits modulo equivalence.

**Theorem (conditional on ordinary cryptographic OWFs).** For every
sufficiently large fixed (k), there is a uniform FP sampler
(smapsto c_s) of actual legal padded codes such that
(T_{N,k}(c_s)), for a uniform key (s), is computationally
indistinguishable from the uniform (M)-bit target, even though
the latter falls outside the image with overwhelming probability.
The sampler and tests are polynomial in the physical paid
lengths; no exponentially long truth table is queried.

Proof. By the standard OWF-to-PRG theorem (HILL) and the GGM
construction, there is an ordinary polynomial-time keyed PRF
(F_s:{0,1}^{N}	o{0,1}), with key length polynomial in (N)
(one can take the ordinary (N)-bit security parameter and the
usual PRF input convention). A PRF with (N)-bit output is
reduced to the first bit. Its evaluation on a key and an input
has a uniform Boolean circuit of at most (O(N^d)) gates for
one fixed (d), by deterministic polynomial-time Turing
machine-to-circuit expansion. Hardwire the key using actual
constant wires, convert the fixed Boolean basis to NAND, and
pay the resulting (O(N^{d'})) gates. Pick any fixed (k>d').
The gate rows refer only to earlier vertices, genuinely compile
to the D2626 width (w), and for sufficiently large (N) at least
two rows remain to reach (G). Apply the existing D2634 two/three
NAND identity padding (using the last output) to get exactly
(G) gates. The literal code is (2Gw) bits. There is no need
to distinguish the source by examining an encoding family or
promise of legal syntax; the code is actually legal.

The PRF distinguisher queries (F) on the (N)-bit encodings of
(j=0,ldots,M-1) and runs an alleged prefix-table distinguisher.
All are distinct for sufficiently large (N). With a random
function these are independent uniform bits; with the PRF they
are exactly the output of the above physical code. Query count
and time are polynomial in (N) because (k) is fixed.
Hence the two distributions are computationally indistinguishable.
The uniform sampler is ordinary FP with explicitly paid input
(1^N) and key; prior D2458/G2444 standard formed compiler can
express such an FP word sampler. No new bare-PV proof of the
cryptographic assertion, or full internal compiler proof, is
claimed here.

## 2. Consequences for actual proof-source strategies

**A. No uniform complete target-only inverse.** Suppose an FP
procedure receives the physical paid parameters and proposed
table (y), and returns a literal code (c) correct on *every*
target in the actual image. No condition is imposed on its
answers outside the image. Verify the code cap and actual
`prefixCode(c)=y`; this is ordinary polynomial time at paid
(M,N,G), and it accepts every PRF sample, whereas even the
maximal acceptance probability on uniform (y) is at most
(2^{2Gw-M}). Hence no such FP procedure exists under OWF.
This still applies if the inverse is randomized with at least
inverse-polynomial success on the PRF distribution. Even an
efficiently clocked recognizer for the image (or any language
between the legal-code image and all-code image) is impossible.
For an algorithm promised polynomial runtime only on positives,
one must fix the polynomial bound and truncate at it; timeout
reject gives the same distinguisher.

**B. No dense, efficient, sound out-of-image property.** If an
ordinary randomized polynomial-time property (A_N(y)) accepts
only outside the actual image, it is always false on our PRF
samples. Therefore the uniform-target acceptance probability is
negligible. A property sound only for exclusion of *legal*
descriptions also satisfies this conclusion, because the sampled
codes are legal. Thus even a one-sided rank, ATA, modular
divisibility, or other invariant that actually proves omission
cannot simultaneously be efficiently evaluable from the proposed
table alone and be true on a non-negligible density of uniform
tables. This is a natural-proofs-style conditional obstruction
on the **particular paid prefix generator**: omitted outputs
exist at overwhelming density, but no efficient sound test sees
a non-negligible fraction. The claim is not a new general
natural-proofs theorem.

**C. Short certificate strengthening.** Let relation
(R_N(y,a)) be FP (uniformly with a fixed checker), with accepting
certificates of at most (Clog N) bits for one fixed constant
(C). Suppose (R_N) logically entails the target is outside
the legal-code image, for every accepted pair. Enumerating all
short certificates implements an FP test
(A_N(y)=exists a;R_N(y,a)). By B its uniform-target density
must be negligible. In particular a purported allocation rule
allowing polynomially many discrete choices of prime, local rank
threshold, short tag, or certificate constant is not exempt from
the obstruction if each accepted choice is checked soundly in
polynomial time and the choice list is polynomially enumerable.
If instead checking uses an unbounded existential proof length,
or a polynomial-length witness that cannot be enumerated in
polynomial time, the argument does not apply. It does not rule
out ordinary proof certificates of superlogarithmic length or
oracle-aided decision tests.

**Boundary with KPT witnessing.** These are actual cryptographic
source/recognition boundaries, not a proof that bare PV cannot
establish dWPHP or SAT separation. A KPT teacher need not be FP,
need not find a reply on every positive target uniformly, and may
use the history/source computation that produced a target (e.g.
the key in the present example if supplied). Indeed the above
source-aware keyed compiler immediately gives genuine preimages.
A KPT student could output an explicit rare missing target,
and B does not rule out sparse efficiently recognizable properties.
Therefore neither OWF nor PH noncollapse is being asserted to
settle Oliveira 5.3 via this lemma. Instead it supplies a
precise stopping condition: a general target-only inverse or
densely applicable deterministic ATA image exclusion cannot be
the missing proof-source normal form under widely accepted OWF.
The remaining route needs genuine proof-dependent constraints
on the reached sources and/or a sparse sound property, not
cryptographic contradiction by mere counting.

## 2.1 Literal reached two-round source

The positive PRF distribution above can be made to arise on an
actual adaptive KPT source, not just in an unrelated circuit family.
Choose the first proposed target identically zero. The teacher
has the following legal family of replies for every key (s).
Use D2706's initial constant gates `(0,0),(0,N),(N+1,N+1)`.
For each key bit add one selector row, either
`(N+2,N+2)` for one or `(N+1,N+1)` for zero. These
are semantically dead as far as the final output is concerned;
all remaining rows, of which there is at least one, are precisely
`(N+1,N+1)`, so emit zero. The actual historical width
is unchanged and all references are strictly earlier.
These replies are distinct literal packed codes for distinct keys;
they all have the same actual zero target. The second student
source reads the left selector field at physical index
(2(3+i)), reconstructs the key, and outputs the fixed
PRF word (y_s=(F_s(j))_{j<M}). This is a fixed ordinary FP
source using the actual first reply code and paid parameters,
with arbitrary other reply codes permitted (e.g. simply
read their fields as Boolean selectors, which also has total FP
behavior). The genuine two-round source therefore has a
second-target family whose distribution is the OWF-hard
target-only inversion challenge above.
No assertion is made that the first teacher is forced to choose
these replies, or that this student wins. In fact the same
teacher can use the known secret key to construct the second
preimage, yielding countertranscripts. This sharpens the
distinction: output normalization that forgets literal reply
provenance may demand an impossible uniform inverse, even
when the **actual adaptive source** admits a simple
history-aware reply through source provenance.

`DeadKey2722.lean` checks exact row count, all field cap,
key-decoder equality with no additional field assumptions,
and zero final gate value in the literal list semantics.
`ZeroNative2722.lean` then proves exact gate persistence, constant
true creation and the last native zero output from these literal
fields; `actual_first_reply` constructs the capped native code with
actual formed `prefixCode` output zero and exact numeric key decode.
Finite controls run 9 first legal zero prefixes with 73,728
additional bit checks and 135 scalar physical checks,
recover each key from the numeric code, and actually feed that
recovered key to the second compiler. This precisely tests the
two-round source structure, with toy keyed output in place of
a secure PRF.

## 3. References (primary sources, verified)

- J. Håstad, R. Impagliazzo, L. A. Levin, M. Luby,
  *A Pseudorandom Generator from any One-way Function*,
  SIAM J. Comput. 28(4), 1999,
  https://doi.org/10.1137/S0097539793244708 ;
  authors' full text https://www.cs.bu.edu/fac/lnd/pdf/hill.pdf .
- O. Goldreich, S. Goldwasser, S. Micali, *How to Construct Random
  Functions*, JACM 33(4), 1986,
  author's copy https://www.wisdom.weizmann.ac.il/~oded/X/ggm.pdf .
  Their PRF construction supplies adaptive polynomial oracle
  indistinguishability; our nonadaptive fixed prefix is simpler.
- Original proof-source target: I. C. Oliveira,
  *Meta-Mathematics of Computational Complexity*, Thm. 5.16,
  https://arxiv.org/html/2504.04416v1 (native D2626 translation
  addresses the stated prefix-map route; arbitrary object proof
  equivalence remains open).

## 4. Kernel and controls scope

`NaturalBarrier2722.lean` checks finite image cardinality, verified
candidate inversion acceptance bound and characterization, sound
certificate failure on samples, and complement cardinality.
This is the finite rational-counting core, not a Lean
formalization of HILL/GGM computational indistinguishability.
`controls.py` compiles nine toy keyed nonlinear shift recurrences
into the literal archived packed NAND format with 137 compact and
256 actual paid gates. It checks 73,728 physical prefix bits using
the independently packed bitparallel evaluator and 135 scalar
physical native evaluations. At (N=32,G=256,M=8192), the code
cap has 4608 bits (stretch positive, not yet the asymptotic
(M/2) calibration). Exhaustive tiny (N=5,G=1,M=8):
all 64 descriptions produce only 7 distinct outputs; all legal
descriptions likewise give 7; 256 literal target candidates
checked by actual candidate verification. These toy computations
do not instantiate a secure PRF or prove cryptography empirically.

The exact `ActualDensity2722.lean` adapter imports the archived
D2626 Code4 and literal prefix semantics, so the count and inverse
verification bounds are proved for that exact formed map rather
than a substitute function. 21 new printed axiom checks across
the four new modules: 5 NaturalBarrier, 4 ActualDensity,
6 DeadKey and 6 ZeroNative, all ordinary Lean axioms only
(propext, Classical.choice, Quot.sound where required), no sorryAx.
The separately rebuilt prerequisite sources are old results and
not included in the new count. The optional `replay.sh` records
the precise source dependency order. The cryptographic and
asymptotic statements are external mathematical consequences of
the cited primary results, not Lean cryptography or a bare-PV
object proof. No new independence theorem is claimed.
