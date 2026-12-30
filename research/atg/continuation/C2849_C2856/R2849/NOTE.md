# R2849 — exact one-round reflection barrier in ordinary SAT packets

No BRCP, coverage variants, paid marker, unary hull, alternate target.
A direct limit of applying a particular primary STOC 2025 technique to
the actual standard-equivalent ordinary D. The key is not the size of
the physical history: it is a separate genuine SAT witness, even when
the actual history and clock are trivially and efficiently computable.

## 1. Primary source and exact difference

[Carmosino–Grosser, Student-Teacher Constructive Separations and
(Un)Provability in Bounded Arithmetic: Witnessing the Gap, STOC 2025,
ECCC TR25-045](https://eccc.weizmann.ac.il/report/2025/045/),
[authors' manuscript](https://marco.ntime.org/whups.pdf):
Theorem 4.5 and Claim 4.6 (pp.18–19 in author version) define
a deterministic reflection template rf(S). On input its own
description D, binary n and round q, it reconstructs S's q-th
query when previous answers have been the analogous indexed
machine-input pairs. This sequence is well-defined independent
of answer correctness. Theorem 4.5 proves validity for high
time-bounded-Kolmogorov-complexity avoidance, since a description
that prints the query in the allowed time IS precisely a
certificate that the query has low K-complexity. Giving a short
machine-input descriptor is a valid teacher response for this
particular game. Claim 4.7 eliminates rounds and the count bound
finishes the contradiction.

Theorem 3.6 separately uses Easy Witness Lemma under a fixed
polynomial circuit upper bound for all NP (their Theorem 3.5):
the query is generated from unary length and existing short
advice, and an honest NP teacher witness can be described by an
advice circuit of controlled size after down-padding. This is
not an algorithm to find that circuit, and the strong global
fixed-power premise is not a credible extra hypothesis here.
The teacher's actual witness bits must still be generated. The
authors explicitly distinguish fixed-exponent schemas from
absolute uniform provability in §4.2–4.3.

For original ordinary D, teacher response consists of ACTUAL
first terminal deterministic history with capped clock and
a genuine Val assignment if YES, or failure of submitted
challenge witness if NO. A replay descriptor is not a genuine
history word; even if expanded at polynomial cost it provides
no existential SAT witness in general. The following native
counterexample eliminates the possible explanation that only
physical time/history cost is responsible.

## 2. Exact literal immediate-YES payload family

For every ordinary literal raw CNF F of m bits (unmarked
payload), define legal historical native deterministic decision
code E(F) with q=m+1 live states. State 0 on EVERY scan moves
directly to accepting terminal q. Its actual actions write 1
on first tape, 0 on others, stationary heads. All other states
are unreachable. In state j+1, for 0≤j<m, all 972 actual
scan rows have destination q, same actions except first tape
write symbol 1 or 2 encoding the actual jth bit of F.
The true historical parser, row serializer and action table
are used; each action in {0,1,2} is valid. No hidden field
outside code grammar. Literal q-header, rank widths, dense
q·972 rows and action fields all paid. Code length O((m+1)log(m+2)).
The fixed student/source extracts F by reading one row from
each unreachable state, recovering all m bits in order and
supplies raw F with e=E(F), unary degree d=1 and empty
submitted witness. Reading input and generating challenge is
ordinary polynomial in e's physical length.

For ANY raw input the actual machine E(F) first terminates
at YES in precisely one step. All accepted terminal histories
have that exact time and sign by historical genuine_first_unique.
Therefore no NO answer is possible even though empty submitted
witness usually fails. Actual historical clock exists at
degree1 since 1≤|F|+2. Entire genuine canonical trace has
O(m log(m+2)) physical bits; capped clock is constant at d=t=1.
All history fields are constructible without knowing SAT
witness, by one real execution and the exact packer.
For actual raw F, a legal complete positive Q answer exists
iff F is satisfiable. The independent separate witness field
is required by the ordinary checker. Lean uses exact old
PCMNativeCert.decision, terminal_sound and genuine_first_unique,
not a mock Boolean decision oracle. Python uses the original
G2004 complete physical Q checker; tests also reject flipping
the sign of the same actual trace.

## 3. Exact algorithmic consequence (no extra premise)

**Theorem.** For this one fixed polynomial-time query source
on variable literal native code e and constant d=1,
a total deterministic polynomial-time uniform response
eliminator that on every input possessing a legal teacher
answer returns some actual valid teacher answer exists
iff P=NP. Equivalently, an FP generalized reflector that
can itself supply these legal native teacher responses
on all positive instances collapses the standard separation.

Proof forward: on ordinary raw F produce E(F) in polynomial
time, run the eliminator, inspect the actual response with the
checker. If F SAT the answer exists and the hypothesis returns
one; accept. If F UNSAT no valid answer exists and validity
check rejects every proposed output. All costs polynomial in
literal F (including e's dense table and packed physical
history). This decides SAT. In reverse under P=NP use usual
deterministic polynomial-time SAT search by bit self-reduction.
On SAT input select genuine witness and assemble independently
available one-step history/clock; on UNSAT return a default
invalid reply. Total FP. This statement does not require
the selected family to be a correct solver: in fact E(F)
does not solve all SAT, which is exactly why a hypothetical
winning proof-source would be allowed to win with a challenge
when no teacher response exists.

The same proof gives exact nonuniform variant with a
polynomial-size response-computing circuit family (or
polynomial-time common polynomial advice depending only code
length): SAT has polynomial-size circuits, and conversely
SAT∈P/poly gives deterministic prefix search using the
polynomial collection of length-adjusted SAT circuits.
Literal E(F) length depends only on m, so advice common across
e at that length remains common across all original m-bit F.
Thus PH noncollapse excludes that stronger reflection
principle, by the classical Karp–Lipton direction. Per-query
existential small descriptions/advice as in CG are not a
common uniform or common nonuniform reflector and are not
excluded by this argument. No claim every fixed essential
proof source requires this hard query. This is a genuine
legal native family of source moves on which automatic
all-source reflection fails, not a minimal winning proof
or an ordinary PV nonproof theorem.

## 4. Precisely when proof-bearing elimination does work

For a reached first-context actual clause F, suppose we
already know the actual positive native history (as for E(F)),
and we are supplied a checked literal resolution refutation
U_A from R2841 for the genuine candidate witness relation A,
comparing its distinguished Horn-backdoor projections.
If A has at least one real valid witnessed output, the
selector restriction/subclause propagation and disjoint
provenance extraction gives its unique projection in time
polynomial in the literal proof and current A. Horn complete
on F as R2825 and check RawParser.verify; now fill the actual
witness field and use previously computed history. This IS
a legal answer to the ordinary Q, not just a descriptor of
the query or guessed output. If the projection covers all
witness bits no Horn completion needed. This supplies a
specific CG-style elimination from a given proof certificate
without asking a teacher on reached positive cases. If A is
empty, no existence claim and no false Q acceptance.
If this occurs on every essential-repeat instance with
first-context polynomial certificate generation and size,
R2817's staged self-specialization still pays the actual
history expansion. Unlike CG's HiKt game, no generic
self-index yields this certificate. Under ordinary OWF and
R2833's isolated genuine Tseitin rank-one instances, a
generic uniform producer for the needed uniqueness
resolution refutations would invert, as R2841. General EF
weak feasible disjunction remains unproved; mere semantic
rank or a short query descriptor is insufficient.

## 5. Verified scope

Reflect2849.lean: 10 clean standard-axiom prints, zero
axiom-free, no sorryAx. Exact legal arbitrary payload code,
historical serialization/readback, one-step actual YES,
genuine first-terminal rows, canonical accepted clocked
certificate, uniqueness excluding any NO packet, and
positive Q-component existence iff actual RawParser.verify.
The full G2004 Q Boolean wire is exercised in finite
controls, not imported as an extra Lean axiom. Asymptotic
P=NP equivalence and CG comparison are external proof,
not a new Lean object-PV theorem or independent proof of
P≠NP. No arbitrary KPT proof normal form established.
No novelty claim for SAT self-reducibility or primary
interpolation argument, only exact native source transfer.
