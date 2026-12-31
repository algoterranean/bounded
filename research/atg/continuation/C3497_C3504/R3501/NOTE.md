# R3501 — Compact negative-certification immunity from a polynomial-round
# EF lower-bound proof

**Main new conditional consequence (external).** Under the precise
HJLM no-provably-sound-certification hypothesis at fixed k, a
hypothetical S₂¹ proof of Oliveira's ordinary superpolynomial
EF lower-bound sentence (Problem 5.15) would imply either:
- EF is not optimal as a Cook–Reckhow proof system; or
- there is a concrete exponentially populous difference-of-NE
  language of compact boundary indices which is NE-immune, in fact
  every NE sublanguage of an associated coNE no-prefix language
  misses almost all of these boundary indices.

This weakens R3493's E=NE comparison to NE=coNE for the conditional
consequence **EF nonoptimality**. It also yields a no-provable
certification statement for these compact indices with no EF
optimality assumption whatsoever. These are logical consequences
of a hypothesized proof, not unconditional resolutions of 5.14/5.15,
and not conventional P versus NP independence. The stronger
assumptions remain explicitly nonconsensus.

## 1. Preserve the precise original source and literature

Oliveira, *Meta-Mathematics of Computational Complexity Theory*,
https://arxiv.org/html/2504.04416v1 §5.2.2 and Problems5.14–5.15:
Ψ_k is the cofinal true-tautology lower-bound sentence with fixed
ordinary EF proof cap |φ|^k; Ψ_EF uses the original smash length
cap |φ|#|φ|. Require the same ordinary EF system and formula/proof
physical size convention as the HJLM fixed k hypothesis; a different
encoding would need explicit proof-size transport and degree
accounting. R3493 specializes Ψ_EF to Ψ_k using its fixed exterior
degree and eventual elementary smash dominance. No new target
formula or additional payment marker is used.

The standard Ježil–Tsintsilidas polynomial-round S₂¹ witnessing
theorem (Thm1.8 i=0, https://arxiv.org/html/2602.19934v1),
applied only to the fixed inner polynomial cap after Parikh
for the bounded matrix, gives the actual FP causal student from
R3493. On x(n)=all-ones n-bit threshold, its q(n)≥1 possible
reply positions and full physical transcript sizes are bounded
by fixed polynomials in n. Replies must be whole actual checked
counterexamples: failed grammar/order guard, genuine falsifying
assignment, or actual EF proof at cap. End-of-student-output
can be considered an additional query; no genuine full q(n)-prefix
exists under its winning guarantee. This is a standard external
extraction, not a serialized proof of an arbitrary student.

Write R(n,j,a) for the ordinary fixed FP check of a whole
properly framed genuine j-reply transcript a, and R(n,j) for
existence of one; 0≤j≤q(n). Dropping the last actual reply
preserves R. Let j*(n)=max{j:R(n,j)}<q(n), and define b(n)=j*(n)+1.
Every genuine maximal j*-prefix yields a legal candidate
φ≥x(n) tautological and without EF proof ≤|φ|^k; otherwise
append its valid bounded reply, contradicting maximality.

R3493 produces an ordinary uniform FP list Γ_{n,j} of propositional
formulas, 1≤j≤q(n), each with n≤|Γ_{n,j}|≤poly(n), such that

    Γ_{n,j} is tautological iff ¬R(n,j).

Use the actual Cook checker circuit for R on paid padded transcript
slots, negate its accepting gate conjunction; use the ordinary
provable Cook interpretation (given accepted transcript compute
all gate values giving a falsifying assignment). The actual
absence Γ_n=Γ_{n,b(n)} is an ordinary genuine tautology for every n;
it can be generated using O(log n) NP decision queries by binary
search in the downward-closed reachability predicate. This does
not require finding a genuine maximal transcript in FP.

Hsieh–Jain–Li–Mathialagan, *SNARGs for NP from Unprovability of
Mathematical Theorems*, ECCC TR26-098,
https://eccc.weizmann.ac.il/report/2026/098/download/,
§4.5 Def4.27/Assumption2: for a specified T⊇PV and fixed integer
k, no polynomially bounded NP certificate verifier simultaneously
(a) accepts certificates for infinitely many genuine EF-hard
tautologies φ and (b) has a T proof of global implication to
EF-LB_k(φ). The authors instantiate in APC1[BPP,LWE,SXDH] as
Assumption3. This is a conjectural restriction on provably
sound certification, not ordinary semantic soundness, and
we do not assume T is S₂¹. A weaker version for bare PV
alone suffices for R3493's implication from EF proof certificates.

R3493 showed HJLM2 + the hypothetical S₂¹ proof implies Γ_n
is a.e. superpolynomially EF-hard: any infinitely recurring
polynomial-length EF proofs of Γ_n can be included with a
genuine maximal prefix as certification of the output φ.
The actual append identity and PV-provable EF reflection
give global soundness, independently of semantic maximality.
We use this precise implication, not merely hard tautologies
existing at some unrelated lengths. R3429 had constant-round
FP-uniform cutoff along a cofinal set; R3493 explained why
EF optimality cannot simply be applied to the variable cutoff
selected by logarithmically many NP queries.

## 2. Compact-language placement and population

Choose a standard exterior integer A large enough that all j≤q(n)
fit A(m+1) bits when m=|bin n|, for all n≥1. Encode (n,j) as
the literal self-delimiting word

    1^m 0 | m-bit n | A(m+1)-bit j.

Require canonical n≥1, exact field lengths and 1≤j≤q(n).
This is a compact input length L=(A+2)m+A+1. A verifier can
construct unary carrier 1^n in time O(n)≤2^m. Reachable
compact pairs form the language R_c of legal (n,j) for
which some whole actual polynomial(n) transcript passes the
original checker. Guess that transcript and verify it in
n^{O(1)} time. Thus R_c∈NE, even with source-dependent
polynomial exponents (fixed after extraction). Also the
predicate R(n,j−1) on legal compact pairs is in NE.

Let N_c be the language of legal pairs with ¬R(n,j).
Then N_c∈coNE (its complement is the polynomial-time
recognizable malformed words union R_c). Define

    B = {legal (n,j): R(n,j−1) ∧ ¬R(n,j)}
      = {(n,b(n)): n≥1}.

This is the difference of two NE languages, equivalently an
intersection of an NE and coNE language (write DNE for
this explicitly defined difference class, avoiding
notation ambiguity). There is exactly one boundary for each
n by downward closure and no full transcript; no prefix
certificate is being inferred from the bare boundary tag.
Since each n with |bin n|=m contributes one distinct word
of the fixed length L, B has exactly 2^{m−1} words at each
such length. Thus B is infinite and exponentially populous
on the specified length subsequence. We do not say that
it has constant density, that it is itself coNE, or that
its complement is immune. Membership in B needs both
positive predecessor and negative next-prefix conditions.

## 3. A standard compact certificate yields an ordinary CR system

Let V be **any fixed ordinary NE verifier with sound accepted
language contained in N_c**. That means on a compact pair
of length L its certificate size, and deterministic checking
time, are ≤2^{cL} for some fixed c. No claim about efficient
successful certificate production. Its padded version Vpad
on (1^n,j,w) merely checks the canonical compact input and
runs V with its actual time cap. Since L=O(log(n+2)), all
genuine accepting certificates fit one polynomial in n,
and the deterministic checking is FP in the explicit unary
n and supplied packet. Guard malformed pairs, cap j and
w size, and reject wrong framing early. All constants belong
to this fixed V, not chosen per certificate. Soundness means
every accepted tuple implies ¬R(n,j), externally.

Define one ordinary propositional Cook–Reckhow proof system Q_V:
- tag0: a standard EF proof, mapped to its conclusion when valid;
- tag1: explicit (1^n,j,w) accepted by Vpad, mapped to the
  literal Γ_{n,j} from the fixed polynomial-time generator;
- malformed/failed inputs map to one fixed trivial tautology.

Q_V is a total ordinary polynomial-time map onto tautologies:
the EF branch provides surjectivity; the cut branch is sound by
V alone and the exact meaning of Γ, not EF reflection or a
new abstract truth oracle. Runtime polynomial in supplied
physical proof length because n is explicitly unary; do not
compute exponentially long Γ from unpaid binary n. The
compact NE checker is deterministic given its polynomial
(n) certificate. If V accepts infinitely many boundary
pairs, then at infinitely many n there is an ordinary
Q_V proof of Γ_n of length poly(n)≤poly(|Γ_n|). No efficient
algorithm for finding that proof or the boundary index is
required. This is **size** simulation, not p-simulation.

Combine with HJLM2 + the hypothetical S₂¹ Ψ_k proof. R3493
gives Γ_n a.e. superpoly EF hardness. Hence at these infinitely
many n EF fails to polynomially simulate Q_V. In particular
EF is not optimal, with a specific ordinary sound proof
system Q_V as separating challenger. Arbitrary untrusted
nondeterministic advice is not used; soundness of V is a
necessary premise for Q_V. A verifier accepting malformed
or nontrue cuts cannot serve.

**Consequences.**
1. If ordinary NE=coNE, N_c has some such NE verifier
   accepting all boundary pairs. Thus HJLM2 plus a hypothesized
   S₂¹ proof of Ψ_k (or Ψ_EF) implies EF nonoptimality already
   under NE=coNE, weakening R3493's E=NE route to obtaining
   a polynomial proof-system simulation contradiction. We
   do not need to make Γ_n itself FP-uniform. E=NE implies
   NE=coNE by complement closure of E; strictness unknown.
   The new construction uses a compact NO certificate rather
   than a deterministic compact decider. NE=coNE and EF
   optimality remain nonconsensus assumptions. Standard
   proof-complexity belief is that EF is not optimal (HJLM
   §6.1 and KP89 context), so **do not sell this as a credible
   independence premise**.
2. If EF is optimal, every NE sublanguage V of N_c must meet B
   only finitely, or Q_V contradicts optimality as above.
   In particular B is an infinite NE-immune difference-of-NE
   language, with the exponential count of §2. Also N_c∉NE
   (if it were NE it would itself cover B); hence NE≠coNE.
   This is stronger than just the absence of a uniform small
   proof producer. It excludes even an arbitrarily sparse
   infinite set of genuine compact cut certificates in any
   fixed sound NE language. It is not a nonuniform hardness
   or average-case statement. An NE verifier allowed arbitrary
   incorrect advice cannot be interpreted as such a sublanguage.
3. The disjunction is nonexclusive: EF might be nonoptimal
   and B still NE-immune. Neither direction is asserted to
   be equivalent to proof existence. No inference from
   P≠NP alone about B's immunity or Γ's actual hardness.
   The main theorem is a new necessary *consequence* of the
   hypothesized S₂¹ proof, not unconditionally an EF lower
   bound or a solved open problem.

## 4. Provably sound compact cut verifiers: stronger consequence without EF optimality

There is also a distinct conclusion under HJLM2 + the
hypothetical proof, **without any EF optimality premise**.
Suppose the padded V verifier above has a T proof of the
ordinary universal soundness clause

    Vpad(1^n,j,w)=1 → ¬R(n,j,a)

for every supplied a, with legal and physical width guards.
Soundness here is exactly this open checker implication,
not the semantic assertion that some chosen advice or oracle
is correct. The object theory need not prove V complete.
Suppose V covers infinitely many actual boundary pairs.

Make the HJLM NP verifier of a candidate φ carry unary n,
j−1 genuine transcript a, actual φ=A(n,a) with grammar/order
checked, and the actual Vpad certificate for j. All
polynomial fields fit poly(|φ|) since |φ|≥n. The exact
PV-provable extension property of the causal transcript
checker (same fixed student's earlier prefix, appended
last slot) makes V's T soundness directly yield EF-LB_k(φ):
given a checked short EF proof of φ, append it as one genuine
reply. Then R(n,j,a·reply) holds, contradicting the accepted
V certificate by its stipulated T proof. The same works
with a falsifying assignment. This uses ordinary syntactic
append/projection identities as in R3493 and does not require
EF to simulate Q_V. It does not rely on T being able to
prove the student wins, nor to prove j is maximal. T-provable
soundness follows on **all** accepted V certificates from
the actual checker identity. On the infinitely many genuine
boundary pairs, take any existing maximal prefix, giving
an actual tautology hard at HJLM cap and accepting witness.
Contradiction to Def4.27/Assumption2.

Thus B must be immune to **T-provably sound** compact
negative-certifier languages even if EF is not optimal
and regardless whether ordinary NE=coNE actually holds.
If standard N_c∈NE and its padded soundness is provable in
T, the above would immediately give S₂¹ nonproof.
Standard NE=coNE alone supplies no such T proof and cannot
be substituted here. If T contained all true universal-open
PV sentences, any such standard sound Vpad clause would
be an axiom, but HJLM2 for that T is a materially stronger
and likely false assumption (authors discuss why semantic
soundness is too strong in §6.1). We do not quietly identify
T with that true-universal theory. This precise separation
of semantic CR-soundness and object-theory certification
is the useful obstacle behind this direct route.

## 5. Explicit finite native certificate and checked scope

Boundary3501.lean imports actual Prefix3493, with native
historical RawParser.verify and Signed3477.histER. It verifies
existence/uniqueness of the finite boundary from genuine
prefix closure; actual valid cut checker acceptance
(specified soundness) excludes every bounded next actual
Val/ER packet on a genuine prefix. The independent DP mask
theorem shows any path from a certified initial state is
in each successive closed mask, so an empty final mask
excludes every complete path. These are exact Lean finite
logical/arithmetical sublemmas, not a new object-PV proof
of arbitrary NE verifier soundness. No NE collapse or EF
nonoptimality assumed in the Lean code.

controls.py uses the actual marked native Val and actual
converted marked EF proof as two genuine response packets
in a finite roster. At each state the candidate is a
literal historical raw CNF. Its actual valid replies and
state update determine a two-state transition relation.
The unreachable alternative state may still have a valid
reply at the chosen stop position. Encode a proposed
length-j path by literal raw CNF clauses blocking exactly
the invalid state/reply/next-state triple assignments,
plus initial state unit. No huge explicit truth-table
formula or alternate source formula substitution. For every
actual physical valuation in the small fixtures, compare
historical raw Val to the actual transition relation
and initial state. A separate polynomial-sized reachability
mask certificate proves no final valid path: verify exact
raw generator identity, initial-state inclusion, closure
under every permitted transition, and final empty mask.
The certificate contains no ER/EF proof of the path CNF.
PathCNF3501 now proves the exact native linkage: actual blocker grammar
contains one clause for every forbidden local triple, actual historical
parser Val gives model of the one-based native clause DB, and each
local clause forces the corresponding actual state/response/next-state
transition. Consequently an actual closed mask with empty final state
excludes EVERY historical RawParser.verify valuation of the exact
encoded path CNF, by the finite mask-path theorem. Python preserves
the same explicit triple and literal ordering. This is a concrete
compiler theorem for explicit finite specified transition tables,
not a normalization of arbitrary KPT transcripts.
Produce an independent native ER refutation on one sample
afterward for additional historical checker control.
This finite example demonstrates independent cut certification,
not that general compact N_c admits small masks. The finite
two-packet roster intentionally omits a real satisfying
assignment of the designated dead formula; all no-path
conclusions are relative to the actual finite roster and
must not be misconstrued as a global hard-tautology instance.

The exact compact codec uses the fixed m-bit n and
3(m+1)-bit index convention, verifying canonical n and
truncated-word rejection in controls. The actual asymptotic
student, CR Q construction, Cook transport, HJLM
assumption and EF hardness consequences are external
proofs with their stated premises. No public push.

**Final receipts.** Pinned Lean4.26.0 with actual historic PaperII.
11 new named kernel checks (Boundary7, PathCNF4; 0 axiom-free),
ordinary axioms only, no sorryAx. Controls3501 evaluates the
actual historical signed checker on raw1768 / ER6625 bits, with
marked truncation rejection and positive empty CNF. Python:
2048 canonical compact pairs, 15 actual literal path CNFs,
3624 actual raw truth rows (10 valid), 5 independent DP
boundary certificates with 40 total mask bits against 6410
raw bits, 15 tamper rejections. Explicitly checks a genuine
omitted SAT witness for the dead roster formula. No generic
asymptotic proof extraction or NE collapse checked in Lean.
From repo root:

    python research/atg/continuation/C3497_C3504/R3501/controls.py
    bash research/atg/continuation/C3497_C3504/R3501/replay.sh Boundary3501 PathCNF3501 Controls3501

Prior NativeERSound2537, Signed3477 and Prefix3493 are built into
temporary path; their reports excluded. No push.
