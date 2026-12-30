# D2730 — direct fixed-map avoidance and actual proof-history information barrier

Patrick has paused BRCP and all its variants. This role treats
the original Oliveira 5.3 circuit-generator route directly, with
no coverage, saturation, added model-selection, or witness-menu
hypotheses. D2722 established an ordinary OWF natural-property
barrier for the literal historical NAND generator. Two further
results sharpen both the positive and negative sides.

## 1. Source-independent conditional provability in the true universal extension

Let the actual historical D2626 map (T_{N,G,M}) evaluate a
packed NAND code with (N) external inputs, (G) gates, on the
first (M) binary assignments. Choose fixed integers
(k,Lge1), (L>k), take (G=N^k), (M=N^L), and the
literal code cap (B=2G,mathrm{size}(N+G)). The map is
expanding for all large (N); also (Mle2^N) eventually.
This includes D2626's original (L=k+1) as a special case.

**Theorem.** Assume there is a language (Hin E=mathrm{DTIME}
(2^{O(n)})), and a fixed (delta>0), such that for every
sufficiently large input length (ell), (H_ell)
requires more than (2^{deltaell}) NAND gates. If
(delta L>k), then the above literal fixed generator admits
an ordinary FP *target-only avoidance algorithm* on every
sufficiently large integer (N), with paid unary input (1^N).
Consequently its eventual dWPHP statement (non-surjectivity
with precisely these parameters) is **provable in the true
universal-open extension of PV**, not necessarily in bare PV.

Proof. Set (ell=lfloorlog_2 Mfloor). Generate all
(2^ell) bits of (H_ell) in order of numeric inputs,
then pad remaining target positions to zero. Actual time
(2^ellcdot2^{O(ell)}=mathrm{poly}(N)) with fixed (L).
No seed, teacher, nondeterministic computation or counterexample
oracle is used. Suppose some actual bounded code maps to this
target. Restrict its input to the low (ell) variables,
setting all higher external input variables to zero. Even
malformed forward references in D2626 read zero: the actual
numeric gate state before gate (j) has width at most (N+j).
Compile a true zero wire with exactly three NANDs:
((0,0),(0,ell),(ell+1,ell+1)).
For every old gate remap an external low variable identically,
an old earlier gate (N+i) to (ell+3+i), and every high
external variable or unavailable reference to the constant-zero
wire (ell+2). Each remapped reference is strictly earlier
than its new gate. By induction on actual numeric wires, the
result uses (G+3) NANDs and computes (H_ell) on its whole
truth table. This contradicts the hypothesis for large (N):
[
  2^{deltaell}ge 2^{-delta}N^{delta L}>N^k+3.
]
The argument works for all large (N), not just powers of two.
The prior ROOT2631 restriction proof/controls use the same
literal malformed-code semantics. No hardness amplification
from one arbitrary exponent to a near-one exponent is presumed.

Since the ordinary FP algorithm has a formed LPV function symbol
in the full true-universal language, its correct output length,
cap, and inequality from every actual allowed code are true
universal-open assertions (with the fixed explicit lower cutoff
and paid marker conditions in their antecedents). These are
axioms of (T_{PV}), so existential introduction proves the
eventual non-surjectivity sentence there. The conventional
external hypothesis is the standard kind of exponential
circuit lower bound used for hardness-versus-randomness;
no such lower bound is established here.

This places a sharp boundary on transferring known general
circuit Avoid hardness (e.g. subexp iO plus coNP not infinitely
often in AM) to our **specific fixed truth-table generator**.
If both the iO premises and the E-hard hypothesis hold, the
general arbitrary-circuit problem lacks constant-query
deterministic inversion-oracle algorithms, whereas the
sufficiently stretched fixed map has an FP avoidance
algorithm with *no* queries. Neither direction asserts
these hardness assumptions logically imply one another.
General Avoid hardness cannot by itself yield fixed-map
nonproof. For the exact original (L=k+1), the E-hard
exponent must exceed (k/(k+1)); arbitrary positive
(delta) is insufficient. Extending the fixed output stretch
can ease the explicit avoidance task, even as image density
decreases. This exact scope is complementary to ROOT2631's
FP^NP hull criterion with an upper-window hypothesis; it is
a direct proof in the true universal extension under an
ordinary *lower*-bound hypothesis, and does not imply a
bare-PV proof of Oliveira 5.3's SAT statement or full
representation invariance.

## 2. Quantitative history-information lower bound for actual KPT source

Use the literal two-round D2722 source. The first target is
zero. For each uniformly sampled PRF key (K), the teacher
uses a distinct legal packed first reply (c_K) with the key
in semantically dead selectors and actual prefix output zero.
The second source decodes that key and emits
(Y_K=(F_K(j))_{j<M}), a genuine native-image target. For
sufficiently large fixed (k), (M=N^{k+1}), all keyed
output circuits fit (G=N^k) by the earlier paid PRF
compilation. The actual prefix evaluator is the literal
historical one. Ordinary OWFs imply the requisite standard
PRF (HILL + GGM, citations below).

Let a fixed uniform FP *history sketch* (A_K=sigma(1^N,c_K))
be any polynomial-length string (not necessarily a fixed
length or support, and not necessarily a short string).
Let a fixed polynomial-time decoder (D(1^N,Y_K,A_K)) return
a candidate packed code. Define success by the exact actual
cap and evaluator equality, not by equality to an expected
key or original circuit. Let (epsilon_N) be its success
probability over random key and decoder coins; let
(H_N=H_2(A_K)) be Shannon entropy in bits over random key
and sketch coins. Crucially, even if the sketch has arbitrary
long strings and its support is not enumerable in FP, the
distribution is sampleable: draw an independent key (K'),
construct the actual first reply, and compute its sketch
using the same FP algorithm and fresh coins. The decoder
then sees only the challenge table (y) and this independent
sample (A'). Verify candidate directly using the native
map. Random-output acceptance is at most
(2^{B-M}), since every verified candidate certifies
actual image membership regardless of the sketch used.

For a PRF output let (S) be the event the *correct* associated
sketch and decoder coins would have yielded a valid preimage.
Couple the independent-sketch attack to the same decoder
coins. On (S) and (A'=A_K), it accepts. Write (p(a)=
Pr[A_K=a]). The acceptance lower bound is
[
  mathbb E[1_S,p(A_K)]
  =epsilon_N,mathbb E[p(A_K)mid S]
  geepsilon_N,2^{-H_N/epsilon_N}.
]
For (epsilon_N>0), the inequality follows from the convexity
of (2^{-x}) and
(epsilon_Nmathbb E[-log_2p(A_K)mid S]
lemathbb E[-log_2p(A_K)]=H_N).
Zero success is vacuous. This is a finite entropy inequality;
it does not assume the sketch itself is uniform.

Under ordinary OWF-derived uniform PPT PRF security the
difference between the two acceptance probabilities is negligible.
It follows that for every fixed sketch-decoder pair, on any
infinite sequence where (epsilon_Nge c>0),
[
  H_N/log Nlongrightarrowinfty.
]
Indeed bounded (H_N/log N) on an infinite subsequence of
constant success would give inverse-polynomial distinguishing
advantage there. More generally on lengths where
(epsilon_Nge N^{-a}) for fixed (a), negligible advantage
forces (H_N/(epsilon_Nlog N)	oinfty) along that sequence:
for any fixed power (d>a), rearrange the bound
(epsilon_N2^{-H_N/epsilon_N}le O(N^{-d}))
to obtain (H_Ngeepsilon_N[(d-a)log_2N-O(1)]).
For an explicitly subexponentially secure PRF with all polynomial
oracle distinguishers having advantage (le2^{-N^eta}),
the identical calculation yields
(H_Ngeepsilon_N[N^eta+log_2epsilon_N-O(1)])
assuming (0<eta<1) (or more generally (eta<k+1)
so random-table error is negligible relative to this bound).
No quantitative subexponential security follows from ordinary OWF.

This is an **information lower bound on a compressed
source-aware teacher**, sharper than simply saying target-only
inversion fails. Even one successful decoder that sees *all*
tables in this actual adaptive family cannot replace the first
reply by a polynomially samplable sketch of (O(log N))
Shannon entropy, under OWF. Low entropy, not just bit length,
is the obstruction. A long repeated identifier with small entropy
also fails. This is not a statement about conditional entropy
(H(A_Kmid Y_K)): an unbounded observer may recover the key
from the target and conditional entropy can be small. The
resource bound concerns efficient readout and source information.

There is a second nonuniform variant (not needed for the
uniform theorem): if PRF security is against nonuniform
polynomial circuits and the sketch is arbitrary, length
polynomially bounded but entropy (O(log N)), a heavy set of
polynomially many possible sketch values captures at least
(1-epsilon_N/2) of keys for constant (epsilon_N).
Hardwire that list into the distinguisher and verify all candidate
inversions. This again breaks PRF security. The uniform sampling
proof above is stronger for actual FP sketches without requiring
nonuniform adversaries.

**Proof-source scope.** The quantitative obstruction is on
uniform normalization of every (or a random constant fraction
of) legal predecessor replies in this source family. A KPT
teacher can deliberately choose one easy zero code, can retain
the actual full key and compile its second reply, and is not
required to give an efficient decoder for all replies. We do
not infer that any arbitrary student proof wins/fails. A
proof-specific normal form limiting which prior replies are
ever reached can evade this obstruction. No theorem of P/NP
independence from bare PV is asserted. These scope limitations
are essential, not semantic guard changes.

## Sources

- Håstad, Impagliazzo, Levin and Luby, *A Pseudorandom Generator
  from any One-way Function*, https://doi.org/10.1137/S0097539793244708 .
- Goldreich, Goldwasser and Micali, *How to Construct Random
  Functions*, https://www.wisdom.weizmann.ac.il/~oded/X/ggm.pdf .
- Ilango, Li and Williams, *Indistinguishability Obfuscation,
  Range Avoidance, and Bounded Arithmetic*, Theorem 21 and
  Corollary 23, original author report:
  https://eccc.weizmann.ac.il/report/2023/038/download/ .
  This is general circuit Avoid with a constant number of inverse
  oracle queries, not a theorem about our fixed map.
- Oliveira survey, https://arxiv.org/html/2504.04416v1,
  Theorem 5.16 proof-source context.
- Krajíček, *Small circuits and dual weak PHP in the universal
  theory of p-time algorithms*, original preprint:
  https://www.karlin.mff.cuni.cz/~krajicek/small.pdf .
  The conditional upper-circuit hypothesis and true universal
  theory are explicitly distinguished from our lower-bound route.

## Verification scope

Standalone finite Lean verifies heavy-fiber paired count and
sound candidate transfer (not Jensen or external cryptography),
and the exact formed historical map adapter verifies random
candidate density and accepted-pair lower bound.
The native controls check 64 actual full literal tables
(524,288 compared bits), 384 scalar physical checks, 6144
paired decoder tests and 224 heavy thresholds including an
unequal-fiber sketch. Toy keyed circuit outputs are NOT a
secure PRF or a cryptographic experiment. They independently
test the exact paired-success and source readout arithmetic.
No public push.

NativeRestrict2730 checks the exact D2626 physical gate-state
high-input zero and unavailable-reference zero properties,
legal remapping, exact mapped readout, emitted mapped NAND,
all previously emitted wires preserved, and final native
output equality. Its three-gate constant construction invokes
the prior checked D2706 literal constants. The ordinary
fixed DAG construction and induction are the external proof
in section 1; no new formalization of the E lower bound,
asymptotic reduction or all of T_PV is claimed.
Additional independent controls check 24,320 actual low
assignment rows and 60 scalar comparisons on non-power-of-two
physical N, with malformed references deliberately included.

Total: 14 new principal axiom prints (5 SketchEntropy,
2 ActualSketch, 7 NativeRestrict), all clean ordinary Lean
axioms only (no sorryAx/additional axioms). All prior
dependencies are exact already checked D2722 and historical
archive; do not count them among these 14. The reproduction
commands below assume the D2722 dependency replay (see its
replay.sh) has been compiled into an existing temporary OLean
path.

```sh
# from role dir, parent repo root in ROOT
export LEAN_PATH="$D2722_BUILD:$HISTORICAL_OLEANS:$MATHLIB_LEAN_PATH"
mkdir -p /tmp/d2730-replay
export LEAN_PATH="/tmp/d2730-replay:$LEAN_PATH"
for f in SketchEntropy2730 ActualSketch2730 NativeRestrict2730; do
  "$LEAN" -o "/tmp/d2730-replay/$f.olean" "$f.lean"
done
python controls.py
```
