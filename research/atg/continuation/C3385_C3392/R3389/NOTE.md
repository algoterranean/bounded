# R3389 — Exponential physical receipt with FP random access and an essential repeat challenge

## Exact restricted-stage result

This is a resource separation for a genuinely signed **repeat-only**
two-stage challenge game using the historical Q, not an unrestricted
negative-D KPT proof nor an independence theorem. It gives a precise
obstruction to replacing long previous records by cheaply answerable
random-access views, even when the later formula is exactly the previous
short formula. The additional premise for the separation is just P≠NP.
There is also an average-case OWF variant.

Let F be a legal raw CNF with n=|F|; for nonempty F choose m=max(1,n).
Its variable width is at most m by the actual unary-name encoding.
Write E_m for the explicit legal native decision code below, d=m+3.
This code always returns NO on every input after T_m steps. First
submit F with an invalid challenge w0 (malformed challenge is allowed
by signed Q; for nonempty positive F the marked empty assignment
already suffices). It has a genuine accepted NO reply z_m,F, independent
of any SAT witness. The actual six fields are

    (unary elapsed, unary degree, [NO], packed first-terminal trace,
     packed clipped clock, marked empty assignment).

Then restrict the second challenge to repeat the **identical raw F**.
The teacher may return the same NO record, which is accepted for every
invalid second challenge. Thus the second stage defeats all Q replies
iff its second challenge is a genuine Val witness (deterministic
first-terminal sign uniqueness excludes any YES). In particular on
all satisfiable F these two stages admit a fixed polynomial-time
student in the *physically supplied record length*: enumerate all
binary assignments of lengths≤m and validate. There are fewer than
2^(m+1) candidates; |z|≥T_m≥2^m. Implement a total FP stage function by
checking physical receipt length≥2^m in binary first (otherwise
return dummy). No promised polynomial runtime in the original short
input is asserted. The empty CNF can be solved directly.

**Theorem.** If P≠NP, there cannot be one deterministic algorithm of
time polynomial in the short input (F,E_m,unary d and binary metadata)
which, even with adaptive random access to any bit of the entire
actual z_m,F, wins this repeat-only second stage on every satisfiable F.

Proof: the actual packed bits of z_m,F are computable in time poly(n,m,
binary index length), as explicitly proved below. Simulate the assumed
algorithm by this random-access routine, and accept F iff its returned
challenge is an actual Val witness. On every satisfiable F it must
output such a witness: otherwise the canonical z_m,F is still accepted
by Q. On unsatisfiable F no such witness exists. On arbitrary input
use standard parsing/totalization, and decide empty F directly. The
result is ordinary deterministic polynomial-time SAT, contradiction.
The algorithm's output may be entirely arbitrary; only the game
success premise requires it to defeat the repeat. The ordinary
marked grammar is Cook–Levin complete with polynomial unary-name
overhead. This proves the implication for standard uniform programs
even without restricting the number of accessed rows beyond the usual
FP runtime.

An average-case strengthening uses any ordinary uniform strong OWF f:
generate the polynomial-size actual raw Cook inversion CNF F_y for
y=f(x), x uniform length m; first m variables encode a preimage and
remaining variables are explicit circuit gates. The witness width may
exceed m, but enumerate **only** m input bits, evaluate the forward
circuit, lift its actual gate valuation. Full-history second stage
wins on all images in time 2^m poly(m)≤poly(|z|) using E_m. A short-view
PPT second-stage algorithm achieving nonnegligible winning probability
would invert f by projecting an actual Val challenge. This works for
noninjective f, does not assume permutations or derandomization, and
is conditional on actual existence of OWF. The deterministic
worst-case theorem above needs only P≠NP and does not assume OWF.

## Native first-terminal counter and exact access

The actual native machine has q=m+3 live states: 0 initial, 1..m init
cells, return R=m+1, carry C=m+2, terminal q YES unused and q+1 NO.
Only the first work tape moves/writes. Trit 1 means bit 0, trit 2 bit 1,
blank trit 0. Pos0 is blank sentinel; positions 1..m contain
least-significant-first bits; input head and all other heads stay zero,
other work cells remain blank. Initial state moves to pos1; initialize
m zero digits, move left from the last digit, return to sentinel and
then pos1. This consumes exactly 2m+1 steps. At carry, on 2 write1
and move right; on 1 write2 and move left into return; on blank at
overflow halt NO, no move. Return moves left until sentinel then moves
right into carry. Full dense code table has 972 rows per live state,
width O(log m), and is uniformly FP constructible.

For v=0,..,2^m−2, let j=ν₂(v+1) trailing ones of v. Increment from
carry at pos1 consumes j carried ones, one written zero, j leftward
nonblank moves and one sentinel move: exactly 2j+2. The overflow
increment takes m+1. The sum of ν₂(a) over a=1..v is
v−popcount(v), since sum floor(v/2^k) counts multiples of powers of 2;
the identity follows bitwise from the binary expansion. Therefore
at the start of increment v, actual time is

    A_m(v) = 2m + 1 + 4v − 2 popcount(v).

A_m is strictly increasing, and overflow ends at
T_m = A_m(2^m−1)+m+1 = 4*2^m +m−2. The cap at degree d=m+3 is
at least 2^(m+3) and exceeds T_m for m≥1. The first terminal is always
NO, all previous rows live. Lean verifies the recurrence for total
carry count and elapsed formula, not the full native transition
induction. Actual implementation uses literal native table serialization
and exact historical trace/clock control checker.

For actual row time t, initialization rows are explicit. Otherwise
binary-search the greatest v with A_m(v)≤t. This takes O(m) iterations,
each arithmetic on O(m)-bit integers. Write u=t−A_m(v).
For 0≤u≤j the carry is at pos u+1, lower u ones reset, higher
bits unchanged. For a nonoverflow v and j+1≤u≤2j+1, return
head is 2j+1−u and digits equal v+1. At overflow final row u=m+1,
state NO, head m+1, all m digits zero. These formulas determine
every cell, state and head from t in FP short data, without allocating
any trace row of exponential width. The exact packed trace consists
of the binary rank header followed by T+1 equal-size rows of
onehot state, onehot input head, five onehot work heads and five
two-bit trit arrays; marker last. Divide a queried index by row size,
then use explicit offsets and the above state formula to obtain the
single bit. The actual clipped clock has d+1 onehot rows of width T+1,
computed by iterating min(T,(n+2)v) from v=1; d=O(m), operands have
O(m+log(n+2)) bits. Unary elapsed/degree and sign/assignment fields
are trivially individually indexable.

The outer old ConePack framing used by NativeOuter2998 is
`1^len(w) 0 w encode(rest) 1`, with base [1]. There are six
fields of binary-computable lengths, so index the framing by subtracting
the known header and payload lengths in sequence; all trailing markers
are 1. This directly computes random access to *the same full
physical z*, not a proposed alternative receipt or abbreviated
representation. Off-range indices can return dummy. In the actual
negative fixture the assignment field is fixed [1].
Historical Python exact checker: C2001_C2008/G2004/packed_q.py;
six-field framing: C3377_C3384/G3382/controls.py; historical
Lean NativeOuter2998.nativeQ_sound. No arbitrary historical code
random-access theorem is asserted.

## Significance / anti-overclaim

The later raw key can be repeated (no new raw key at all), and its
witness output can be short, yet replacing long earlier chronological
records by even a perfect efficiently queryable representation of all
their bits and imposing a polynomial **short-input** evaluation budget
need not preserve the ability of the later source to defeat Q.
The obstruction is computing the later witness, not information lost
by a summary: complete bit access is available. An already-known
shorter source could choose another formula or solve the first stage;
this theorem instead forces the prior actual NO record and the
repeat-only second stage. The code itself always rejects and need
not solve global SAT. We therefore do not claim any hypothetical
unrestricted KPT proof of ¬D has such a required repeat-only family,
any unrestricted source cannot be normalized, or that ¬D is unprovable.
Neither proof-source extraction nor a credible additional premise
implying full negative-D nonproof is obtained. This complements
previous actual full-tree roster and time-hierarchy obstacles by
isolating a succinct-access *essential valid repeat* game under
the ordinary P≠NP premise (no new independence result).
Prior exact inverse-lift controls R3365/R3373; prior first-round/length
progressive restriction G3342. No claim novelty over general succinct
computation or SAT self-reducibility.

## Reproduction

Pinned Lean 4.26: Chronology3389.lean has six clean principal checks,
zero axiom-free; abstract forced-repeat and witness projection, carry
recurrence exact, exponential elapsed and unique interval. No sorryAx.
No Lean implementation of full random-access native checker or
asymptotic proof is claimed. controls.py uses genuine physical native
code and actual Q, toy noncryptographic many-to-one AND/XOR inversion
CNFs. Whole live/terminal rows and bits tested on small m, sparse
astronomical-time single-step checks separately labeled. No toy OWF
security claim.

Native stdout: 38 literal NO repeat games, 3,250 full actual rows,
19,020,922 six-field bits, 211,714 exact random-access bit comparisons,
38 projected real second witnesses. Additional 1,290 local transitions
and 500 bit-totality probes at widths 16,32,64,128,256 use sparse
arithmetic, not materialized astronomical histories.
