# Z2851 — WHUP scope and actual native unary-label challenge growth

Primary Carmosino–Grosser, Student-Teacher Constructive Separations and
(Un)Provability in Bounded Arithmetic: Witnessing the Gap,
https://marco.ntime.org/whups.pdf and https://eccc.weizmann.ac.il/report/2025/045/
(STOC 2025). §4.2 explicitly warns that Theorem4.5 student-teacher
runtime n^c lower bound for high-K string avoidance at c+1 does not imply
unprovability of each fixed HiKt[c]: KPT may produce arbitrary exponent
q_c for each separate proof. Theorem4.5 teacher answer is a machine/advice
*description* whose computation recreates student query, and its short
size is what allows reflection. It is not a satisfying assignment or
literal first-terminal physical packet. §4.11 linecount WHUP assumes
fixed proof line bound, fixed n0, fixed witness-size term t(n);
§4.13 defines runtime parameter p occurring only as time argument of
run; §4.14 VPV poly-runtime WHUP and §4.16 V1 analog also assume
fixed t(n), n0, and proofs across all c, then conclude absolute
witnessing for infinitely many c with n and c unary as separate inputs.
These are hypotheses, not known witnessing theorems. §4.18 uses them
to separate VPV and V1 from VAPC via high-K schemas; this is prior
conditional theory separation, not ordinary P≠NP independence.
§5.9 V0# WHUP and Thm5.10 obtain P≠NP, but not two-sided independence.
NP⊆fixed SIZE teacher elimination is not a credible consensus premise.

For actual D=∃e,u∀F,w∃z Q(e,u,F,w,z), setting |u|=fixed c gives
separate positive D_c. PV⊢¬D implies every PV⊢¬D_c. The converse
does not follow from separate fixed-degree proofs, nor does usual
Herbrand extraction control exponents across them. A model of D
consistent with all standard-degree ¬D_c must have nonstandard degree.
If a proof of ¬D yields absolute finite-round KPT source already, the
WHUP is not needed for that step; difficulty is defeating *actual*
teacher replies using physical packet, not a run descriptor. No
free descent from the stronger WHUP/PAL schema or high-K avoidance.

Crucially the fixed absolute t(n) hypothesis does not hold here if
n is fixed machine description size and witness X requires outputting
actual counterexample F. Fix a standard correct total (possibly
exponential) SAT decision/search machine E. For any fixed finite
roster of F, all real executions terminate with valid sign/witness
and become timely under (|F|+2)^d as d increases. Thus there is
no uniform bound on actual counterexample formula size independent
of d for this fixed E, even if P≠NP. FiniteClock2851 proves all
finite actual times can be covered by a common exterior degree.
Parikh for each schema separately can at best give d-dependent bound;
cannot feed that to WHUP while preserving fixed t(n). Input n includes
degree? Then runtime parameter substitution and fixed n are different,
and the finite roster argument cannot force contradiction; must
analyze explicit actual size-growth in d. No generic truth or
proof-derived absolute witness assumption closes ordinary D.

## New exact native representation-specific growth lower bound

RawDistinct2851 imports archived PaperII. Its actual unary literal
encoding length is 3(i+1)+6 for literal variable i. Define v as the
number of distinct raw IDs of a CNF F; de-duplicate actual occurrence
list, sort it, show every distinct sorted index increases at least one
and sum of i+1 at least v(v+1)/2. Each such index is paid in full by
at least one actual literal occurrence. Lean checks the exact bound
3*v*(v+1) ≤ 2*length(encodeCNF F). This is distinct from formulaWidth
(max ID +1) which may be much larger than v. A fixed standard native
correct SAT machine can enumerate 2^v assignments to distinct names,
check raw CNF, output full-width satisfying assignment filled with
zeros for unused names or NO if none. The historical unary width
bound ≤raw length pays full witness. Actual standard implementation
uses polynomial memory/write/scanning overhead, fixed native simulator
at most polynomial overhead, so for L=raw length, time T(L)≤
(L+2)^C 2^{C sqrt(L)} for some fixed C. This external algorithm
bound, together with original native E compiler, is not rederived
in Lean here. No separate paid clock marker or new target.

If any actual input misses degree-d clock for this E at d≥2C,
then d log2(L+2) < C log2(L+2)+C sqrt(L), so
sqrt(L) > (d/(2C))*log2(L+2). Since log≥1 this first implies
L> d²/(4C²), then log(L+2)≥Ω(log d); consequently L≥Ω(d² log² d)
for all sufficiently large d. Thus any hypothetical sound complete
absolute KPT refuter of ¬D must (along genuine replies of this
fixed E) produce a query of raw length Ω(d² log² d) before
its first failure, for every large d. For every legal timely query,
E provides actual correct terminal packet and handles any submitted
w. There is no logical sign failure because E is truly correct.
If proof source has a genuinely subquadratic or uniformly O(d²)
bound on raw query lengths along these actual paths, it is defeated.
This is **only representation-specific** (unary literal indices);
binary-index formula encoding does not give the square-root
count bound. Standard semantics, proof extraction and packet
materialization inherited from ROOT2847. This does not prove
ordinary D independent, does not force all FP sources to be small,
and adds no consensus hypothesis. It identifies a stronger necessary
source's actual challenge-length growth, preferable to pretending
absolute polynomial witnessing alone defeats it.

Oliveira OP5.5 (bounded hierarchy separation) is distinct: CG Thm4.18
gives conditional VPV/V1 vs VAPC separation under WHUP, not a separation
T2^i≠T2^j or proof that PV⊬P≠NP. §5.8 concerns circuit lower-bound
unprovability; §5.14 fixed-polynomial EF lower bound nonproof; no CG
statement establishes either unrestricted. Previous Z2843 primary
review https://arxiv.org/pdf/2504.04416 maintained. Neither high-K
short descriptors nor WHUP permits replacing actual SAT witnesses and
histories by descriptions. No new claim of priority, no BRCP or variants,
no public changes.

Verified 9 principal Lean outputs (7 RawDistinct,2 FiniteClock), no
sorryAx, only ordinary propext and Quot.sound. Standard native syntax
imports historical PaperII plus Std core sort lemmas. Replay order
RawDistinct2851 FiniteClock2851; hashes recorded.
