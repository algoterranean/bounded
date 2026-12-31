# R3605 — robust advice elimination for actual adaptive NP-source evaluation

## Result and correction to previous premise comparison

The following ordinary complexity implication is proved here by a
length-wise version of the classical adaptive path technique:

    E^NP ⊆ r.o.(EXP/poly)  iff  E^NP ⊆ r.o.EXP.

In particular the advice alternative in R3597 §5, although originally
proved there only for UOpen, also suffices for the same actual U_1
and ordinary T₂¹ consequences (including S₂¹ and the indicated true
universal bounded axioms) of R3597 §§1–4 and G3422. With P≠NP this
therefore gives ordinary conditional independence of the unchanged
historical BinaryTDec. But this is **not** a genuinely weaker premise
than the robust deterministic simulation already stated in R3597.
Both are nonconsensus upper-bound assumptions. No result from P≠NP,
PH noncollapse, or conventional OWF alone is obtained. This cycle
corrects the apparent additional freedom of polynomial advice and
handles arbitrary adaptive NP-oracle source evaluation, without an
extra finite-source grammar.

Here r.o. means one fixed machine (plus an arbitrary common advice
string per length in the advice formulation), correct on **all**
inputs at lengths in one set S containing arbitrarily long polynomial
windows [m,m^k] for each standard fixed k. It does not mean
input-dependent advice or a list of possibly mixed independent bit
answers. The reverse implication is immediate with empty advice.

Primary prior work: Harry Buhrman and Steven Homer,
[Superpolynomial Circuits, Almost Sparse Oracles and the Exponential
Hierarchy](https://citeseerx.ist.psu.edu/document?doi=b34182dc45a624fcfb41e86958d205059488da61&repid=rep1&type=pdf),
FSTTCS 1992, LNCS pp.116–127; see also Buhrman's dissertation
[Resource Bounded Reductions](https://eprints.illc.uva.nl/id/eprint/1959/3/DS-1993-02.text.pdf#page=78),
Theorem 4.12 and Corollary 4.13 (all-length EXP^NP⊆EXP/poly
implies EXP^NP=EXP, and higher fixed levels), and Corollary 4.17
(linear-time-exponent/linear-advice variant). The dissertation's
proof explicitly enumerates possible advice and selects a leftmost
valid accepting path in a nondeterministic representation. Our
YES-first adaptive transcript technique is the same basic method;
no claim of novelty for advice enumeration or the all-length result.
The length framing and window bookkeeping follow Fortnow–Santhanam,
[Robust Simulations and Significant Separations](https://arxiv.org/abs/1012.2034),
ICALP 2011, §§2–3. This is a robust adaptation for the actual
proof-source interface, not a claim of priority over all possible
robust advice-removal literature.

## 1. Fixed universal annotated run language

Use deterministic charged-oracle machines querying ordinary SAT,
with self-delimiting code p, input x, unary log-cap ℓ and output
coordinate/mode. Physically run p(x) for at most 2^ℓ ordinary
steps (including writing all oracle queries and outputs), recording
all queried SAT instances and answer bits in order. At every positive
oracle answer recover a satisfying assignment by SAT self-reduction.
Fix a canonical padding and lex-first assignment convention just to
define this one bit language; **the later validity checker does not
require canonical assignments**. On malformed input or timeout use
fixed deterministic conventions. Include the actual output and a
status flag. All strings in this annotated packet have total length
at most poly(2^ℓ+|p|+|x|) under a fixed universal representation:
source tape history if included is also polynomial in the same
physical bound. The YES assignment cost is polynomial in explicit
query length, and all such lengths together are paid; the annotation
is thus computed by a single deterministic E^NP interpreter J.

Define J as a Boolean language of separately framed length-bit and
packet-bit queries: one descriptor (= p,x,ℓ), one length/bit mode
and a coordinate, then canonical padding ignored by the interpreter.
For each descriptor the physical packet length has a known bound
L≤2^{O(m)} on descriptor length m, so the length field and every
index need O(m) binary bits. The decoder returns 0 for any
out-of-range index. For descriptors bounded by m, all length and
payload queries fit at one prescribed padded length N(m)=m^C
for a fixed sufficiently large C (small sizes handled separately).
Thus J belongs to ordinary E^NP. This interpreter is independent of
which finite Herbrand source will subsequently be queried; no
closure under arbitrary advice is assumed.

Under the premise obtain one fixed deterministic EXP algorithm A for
J with advice length at most N^c, correct for every query at each
length in its robust set S with one common advice a_N. We can pad
variable advice to a uniform fixed length bound using conventional
self-delimitation, or equivalently enumerate all words of length
≤N^c. The fixed EXP time allowance is on the full query+advice input
and remains 2^{N^{O(1)}}. For each candidate a run A on all needed
length/bit queries at the same N, using that same a throughout.
Reject purported lengths >L and all malformed encodings. There
are ≤2^{N^c+1} candidates and ≤2^{O(m)} payload queries per
candidate, so the total deterministic time is 2^{N^{O(1)}}.

## 2. Causal replay and maximum feasible answer string

Independently replay p(x) up to the charged cap, supplying the
candidate packet's answers in order. Reject if an actual query
is missing, differs from the listed query, or runs past its declared
physical slot; reject extra unused entries. Check each YES answer
with its supplied assignment by actual ordinary SAT validation (for
historical native CNF use exactly the original marked Val checker);
NO is not checked. Also check output/status against the replay,
which is unique given the listed answers. Feasible transcript means
precisely this one-sided condition. An invalid SAT encoding is
interpreted by the fixed complete language, so a fake positive on
an invalid encoding cannot be accepted. A legal NO can be false.
No proof/certificate of UNSAT is required.

The genuine transcript is feasible. Every feasible transcript
whose answer path differs from the genuine one has a first divergent
answer (if no divergence exists, the deterministic replay ends at
exactly the same point, so neither completed path is a proper prefix
of the other). At that query both runs have the same previously
answered prefix, so they ask exactly the same actual SAT question.
A false-positive YES where the true answer is NO cannot have a valid
assignment. The only possible first divergence is candidate NO
where true answer YES. In lexicographic order 0<1, the candidate
answer string is then strictly smaller. Thus the lex maximum of
the **feasible candidate answer strings** equals the genuine answer
path whenever the genuine path occurs. Ties may contain different
valid YES assignments, but have the same actual machine output.
We maximize answer strings, **not the physical packet bytes** (whose
certificate fields need not have any useful lex order).

At N∈S, the genuine common advice reconstructs the genuine packet.
Enumerate all candidates as above, discard infeasible ones, and
select one with lex greatest answer string; hence the selected
run's output is exactly the actual oracle answer. Off S, it may
return a false NO or any fixed default. The algorithm need not
recognize S or know the correct advice. This is deterministic EXP
with no advice. No independence claim based on truth of candidate
NOs alone.

Apply the evaluator to a fixed E^NP language L₀: fixed p, log cap
ℓ=O(|x|), descriptor size O(|x|), and a padded framing length
N(n)=n^C (increasing C or using (n+2)^C removes finite constants).
Its correct lengths include {n:N(n)∈S}. That set is robust: given
window exponent k and arbitrary lower threshold H, pick a good
window [u,u^{Ck+O(1)}] with u≥H, large enough for framing constants.
For every n∈[u,u^k], u≤N(n)≤u^{Ck+O(1)}, so every required bit
query has good length. This proves L₀∈r.o.EXP. Since p was arbitrary,
E^NP⊆r.o.EXP. Standard polynomial padding also transfers the result
between E and EXP source-class formulations at the EXP target.

The specific adaptive finite oracle contexts from G3422 may read
all previous actual receipts. Their deterministic NP-oracle output
functions are now evaluated by R3597's ordinary deterministic
robust compact interpreter with no change to degree-carrier, clock,
paid elapsed history, or actual native Q. That earlier finite
source proof selects a sufficiently wide good window and performs
actual self-replay with strictly prior physical receipts. The
result is negative-D nonproof in the named U_1 and T₂¹ scope, **not**
a new all-model PA theorem or arbitrary source normalization.

## 3. Additional infinitely-often calibration (no ordinary D corollary)

The same base technique also proves E^NP⊆i.o.(EXP/poly) iff
E^NP⊆i.o.EXP, where i.o. means whole-length agreement at infinitely
many lengths. For input size n, use the same descriptor and index
framing, but try every padded length N in [n^C,(n+1)^C), and every
advice at each. Their number is polynomial in n and their individual
cost bounds are uniformly EXP. Maximize over the union of all
feasible transcripts. For every sufficiently large good length N,
there is exactly one n=floor(N^(1/C)) and the correct packet at
that N is among the candidates for every input of size n. These n
are unbounded because each interval is finite. Wrong advice and
wrong lengths cannot exceed the true causal path. This does not
create robust windows from a merely infinite set, and supplies no
arbitrary finite-source counterstrategy at a common isolated good
length (the subsequent full physical receipt may exceed the same
compact unary cap). Do not extract a conventional independence
claim from this i.o. variant alone.

## 4. Checked artifacts and exact limitations

AdvicePath3605.lean proves four finite semantic lemmas on an
unfolded adaptive decision tree: true path feasible; any feasible
path agrees exactly (including output) or is lex strictly smaller;
strict order irreflexive; a feasible selected maximal roster entry
with the true path present must be exact. One lemma is axiom-free,
three use only propext. This is not a Lean verification of the
complexity implication, historical machine parser, or external
Herbrand theorem.

controls.py is a native historical raw SAT Val test deck; adaptive
next query depends on preceding signs and stops at variable depth.
It reconstructs a full packet from one common candidate bit-decoder
advice, checks actual formula indices, lengths, original raw
assignments and replay output, then selects maximum feasible answer
path. 6,253 actual raw Val checks, 203,280 compact bit queries,
3,648 candidate packets (2,064 feasible; 1,584 rejected), including
1,566 feasible strictly smaller false-NO paths; 192 exact adaptive
runs at good lengths and 192 deliberately corrupted off-good cases.
These finite controls are not an implementation of an unknown
EXP/poly simulator or whole source counterstrategy.
