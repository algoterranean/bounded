# D2714: concrete nonuniform single-source coverage and stronger LFIP scale obstruction

## Matching-scale hypotheses

Fix a total ordinary unary polynomially balanced NP search
relation V(1^m,w), and positive integer scale s(m) computable
in FP on unary m, with s(m)/log(m+2)→∞. Assume (U) one
fixed complete deterministic witness finder takes
2^{O(s(m))} time; (H) for some fixed ε>0, every deterministic
O(2^{ε s(m)}) finder succeeds only finitely many m.
These are strong matching-scale quantitative hardness
hypotheses, not P≠NP, ordinary ETH, or NP-machine alone.
Do not claim any such family exists, nor assume a fixed
linear scale after the user's ETH correction. Use the
actual known deterministic upper scale if matching lower
hardness is hypothesized. The result identifies boundaries,
not a proposed mild consensus premise.

## 1. Genuine effective nonuniform saturation on ONE padded relation

Use ROOT2711 square-shell padding t=(m+k)^2+m+1, decoder
s0=isqrt(t−1), m=t−1−s0², k=s0−m (invalid if m>s0).
Define W(1^t,w)=V(1^m,w) on valid seeds, false otherwise.
For the singleton actual native roster of W's marked Cook
CNF, use previous verified standard FP witness lift/project
between V and native Val, not an external SAT oracle.

**Theorem:** under (U),(H), this SINGLE padded relation has
an effective catalogue of individually eventually saturated
positive mask producers whose activity meets every infinite
unary-P region in a fixed member infinitely often. Yet no
common-degree uniformly recognizable support catalogue can
have that property (even arbitrary per-index constants).
No single cofinally active saturated supplier exists.
This is precise singleton-family ESCov, NOT unrestricted
universal census ESCov or BRCP.

Let λ(t)=max(1,binary bitlength(t)). Include empty-mask
supplier active on invalid codes (genuine unsatisfiable).
For each fixed d≥1 include positive supplier H_d active
on valid t with s(m)≤d λ(t). Run (U)'s complete finder on
m and lift checked witness. Fixed d costs polynomial in
unary t because 2^{C s(m)}≤(2t)^{Cd}; all positive
singleton coverage, hence saturated.

For every clocked unary P decider S_i, add an empty-mask
supplier B_i with following explicit record-support rule:
scan t increasing, maintain rank r and last selected base
m_last initially zero. Select t iff valid, S_i(t),
m>m_last and s(m)≥(r+1)λ(t). On selection increment r,
set m_last=m, output empty marks; otherwise fail.
Membership on unary T is computed by replaying t≤T with
the fixed S_i clock and polynomial shell/scale arithmetic,
so each belongs to P. Effective enumeration of all clocked
P deciders yields an effective catalogue with per-index
polynomial degrees. Never decide semantic saturation or
whether its record subset is infinite.

Safety of EVERY B_i: finite active supports are vacuously
eventually saturated. On infinite record supports, bases
strictly increase and s(m)/λ(t)→∞. Suppose a fixed unary
FP routine h(t) supplies valid W/native witnesses on
infinitely many such seeds; project to V. Let e be fixed
degree for h, projection and verification. Choose fixed
δ>0 with (e+O(1))δ<ε. Eventually these t satisfy
t≤2^{δ s(m)} by the record ratio. On input m enumerate
all t≤2^{floor(δ s(m))}, retain actual codes of base m,
run h and verify/project; return first witness. Do not
need to test record membership or know its cutoffs.
Counting the number of trials and physically writing
unary inputs gives 2^{(e+O(1))δ s(m)}poly(m)≤2^{ε s(m)}
for large m. Infinitely many distinct bases would be
solved, contradiction (H). So every fixed FP competitor
makes only finitely many missed-witness successes on
B_i's activity. These actual valid W instances remain
ambient satisfiable; empty mask is not ordinary UNSAT.

Coverage: for any infinite unary P S, either infinitely
invalid, or some fixed d has infinitely many S-seeds
with s(m)≤d λ(t), or along valid S-seeds the ratio
s(m)/λ(t) tends to infinity. In final case m is also
unbounded and tends to infinity, since bounded m has
bounded scale. For the actual S decider, every current
finite record rank/base threshold eventually has a
candidate, hence infinitely many record hits inside S.
The effective catalogue is safe for ALL entries, including
those from arbitrary S_i, because the record transformation
enforces growth on each infinite activity; no unknown
semantic membership oracle.

If a uniform same-exterior-degree support recognizer existed
for ANY such catalogue, ROOT2703/ROOT2711 timeout-aware
greedy finite-cover lemma works on this singleton: finitely
many supports cover cofinitely. Combine their fixed mask
suppliers by first active choice. On positive singleton,
saturation of empty-mask hits is exactly partial-finder
success-domain domination on W. ROOT2711 polynomial next
padding boundary then gives a complete FP witness finder
for V (up to hardcoding finite exceptions), contradicting
(H). Thus this genuine nonuniform-degree catalogue supplies
a restricted escape from uniform UOpt, rather than merely
an abstract nonuniform quantifier condition. It cannot be
promoted to arbitrary polynomial rosters/census.

## 2. Matching-scale hardness obstructs the actual WEAKER LFIP

New extension of D2482 (recovered in
recovery_20261230/D/D2482.md), which required BRCP plus
GlobalSafety. **LFIP alone** from A2582 already implies
arbitrarily small fixed exponential-rate i.o. retrieval
for such printable witness families, and is inconsistent
with (U),(H) under the following scale regularity.
Assume now s nondecreasing unbounded, inverse
max{n:s(n)≤x} FP in unary x, and s(n+1)≤C_s s(n)
eventually. Fixed positive rational polynomial scales satisfy
the corresponding integer-rounded conditions; any improved
actual search scale requires its own verification. Compile
V to actual unary FP always-satisfiable legal raw marked
CNF generator g(1^n) using previously checked standard
Cook/native witness lift/project. Polynomial overhead
absorbed since s=ω(log n).

For m≥2 set l=floor(log₂m), one fixed roster
G(m)=[g(1^{n_i(m)}):1≤i≤l],
n_i(m)=max{n:s(n)≤i*l}. Use default legal rows when
undefined/early. Ordinary unary FP: inverse hypothesis
makes n_i poly(l), and roster count ≤l. For every FIXED
exterior i, (U) on n_i and native witness lift costs
2^{O(s(n_i))}poly(n_i)≤m^{O(i)}, a single ordinary
FP witness routine h_i for that actual raw row, with
dummy when absent; no common polynomial degree required.
A2582's actual flattened witness-menu recipes cover
each of these fixed programs. The compiled G is one
legal roster descriptor r of the historical controller.

Assume LFIP. For this fixed r, there is one exterior
K(r) supplying its actual bounded first-hit prefix.
For each fixed i, events C_{r,K(r)} and S_{r,h_i,K(r)}
have unbounded common intersection. On large such m,
row i is present and its first-hit scan returns some
row. The selected bit cannot be NO because h_i yields
a valid represented-menu witness, contrary to the
local safety event. Therefore the selected YES row
has actual genuine validated Val assignment; project
it to V. A later YES cannot repair an earlier unsafe
NO, so the actual first-hit event is essential. This
uses no globally safe or ambient sound checker. The
actual paid prefix and witness representation are
A2582's already checked historical semantics (external
assembly here, no new controller replay).

For each fixed i construct deterministic algorithm on
unary n: enumerate all integer l with
s(n)≤i*l<s(n+1), and all m in [2^l,2^(l+1)−1].
Run the SAME fixed-prefix actual scan for g(n), check
genuine selected YES witness and row identity (actual
original native validator), project to V, else fail.
For each fixed i, unbounded successful physical seeds
give unbounded n_i(m), hence infinitely many genuine
successes. The entire actual fixed-prefix scan and
roster generation/verification have one exterior degree D,
independent of queried i; i is just a row index. Enumeration
of all relevant buckets and physical unary inputs takes
poly(n+i)*2^{O(D(s(n+1)/i+1))}. Choose fixed i large
enough that rate <ε using scale regularity and absorb
poly overhead. Thus (H) contradicted. This extends D2482
necessary rate implication to the weaker LFIP precisely
through first-hit events, not reintroducing GlobalSafety.
One may also apply prior D2482 explicit scheduler to
merge rates into one subexponential i.o. algorithm;
not needed for contradiction. LocalScale2714 checks
finite positive extraction, cofinal common event and
unbounded image quantifier; actual controller/runtime
transfer and asymptotic contradiction mathematical.

Conclusion: under the SAME quantitative matching hard
family, effective genuinely nonuniform-degree saturation
is possible for its SINGLE padded relation, yet arbitrary
growing-scale roster LFIP fails. This is direct evidence
why local individual relation coverage cannot be promoted
to global native diagrams. No unconditional independence
or claimed NP-machine-alone obstruction. No novelty
priority claim beyond extension of our checked premise
chain.

## 3. Verification

RecordSupport2714 six standalone clean Lean reports:
selected threshold conditions, rank/base progress,
monotonicity, no-hit constancy, cofinal hit existence.
LocalScale2714 three clean endpoints: first selected
positive witness, cofinal extraction, unbounded image
(one axiom-free). Nine principal checks total, no sorryAx,
ordinary axioms only. Ordinary runtime and hard-family
consequences are explicit external proofs, not asserted
kernel complexity collapse.

Native controls: 3,200 square-shell pair/inverse/successor
comparisons. Record selector on four finite region
families through t=20,000: diagonal 139 selections,
bounded polynomial orbit 70, fixed fiber 1, all valid 139.
Exact prefix replay membership verified. Actual historical
marked Q.Val growing-scale fixture: 65 actual roster
occurrences including duplicates, 30 genuine positive
first-hit checks, 11 actual local conflicts from earlier
NO despite subsequent YES. These are finite ordered
singleton-pack fixtures, not actual full LFIP execution
or evidence of asymptotic hardness. No push.

## 5. NSCov obstruction independent of the schedule interpreter

ROOT2719's non-effective NSCov removes effective enumeration
but still requires each fixed canonical-census H to be
eventually saturated on its own chosen infinite P region,
relative to every fixed unary FP missed-witness routine.
Under the same matching-scale hypotheses (U),(H), **NSCov
also fails**, regardless of any chosen schedule or numeric
advice interpreter. Proof: the fixed growing-scale roster
G(m) above embeds as literal occurrences in the actual
canonical census at N=(m+2)^d for a fixed exterior d
by ROOT2695's generator dilation. The image of all
m≥2 under this fixed power is an infinite P region.
Apply NSCov to that region: a fixed H and an infinite P
refinement of those dilated seeds, with H saturated there.
For each fixed row index i, the brute-force/known-upper
h_i(m) discovers its genuine witness in ordinary FP unary
m. On N in the dilation image, compute exact inverse m,
locate the specific literal row occurrence and lift the
witness using exact native witness codec; this is one
fixed unary FP missed-row routine in N (output failure
elsewhere). Saturation forces the designated occurrence
marked on all sufficiently large retained N. Extract its
genuine checked witness from H at N=(m+2)^d, and use
exactly the same l-bucket enumeration on target n.
The dilation and fixed H runtime merely multiply the
one fixed exponent in m by a constant independent of
queried i; selection of i large relative to ε gives
the same contradiction (H). Thus removal of effective
catalogue, globally safe checker, and even choice of
schedule cannot fix this particular matching-scale
obstruction to arbitrary census saturation. This proof
uses actual canonical occurrence/dilation laws and
witness projection externally, not a new replay of
root's schedule interpreter. Singleton padded-relation
catalogue still exists under those hypotheses, so the
gap is arbitrary growing roster coverage, not merely
uniformity or effectiveness of support recognition.

Post-ETH/SH caveat sharpened: matching hardness at a
correctly calibrated *improved* upper scale is not
logically ruled out merely by a subexponential SAT
algorithm replacing an older linear exponential
upper scale. However neither ordinary SH (worst-case
decision) nor generic NP-machine gives a total unary
printable search family with matching deterministic
upper and i.o.-lower retrieval scale. No claim that
the present hypothesis is a safe generally believed
assumption; it could itself fail. The conditional
NSCov and LFIP obstructions are exactly under (U),(H)
with scale regularity and actual fixed polynomial
native witness transport.
