# Z2883 — all maximal repairs already #P-hard; primary novelty and proof-system boundary

## Same minimally UNSAT family, ordinary critical-assignment count

Use exact ROOT2879's H(F), from nontrivial normalized #2SAT F:
two independent copies of its n named variables, each clause replicated
r or r(m+1), guarded block A_j=(¬t_j∨C), B_j=(¬s_j∨t_j),
D_{j,l}=(¬s_j∨¬l), plus width3 OR-chain over all selectors s.
Minimality/explicit short Resolution proof ROOT2879/G2876.
Strict-three-distinct version replaces every binary clause D by
(D∨v_D),(D∨¬v_D), unique bit per binary clause. No new gadget.
We strengthen the interpretation of its count invariant: EVEN
the ordinary model count of ANY SINGLE CLAUSE DELETION (maximal
satisfiable repair), WITH its supplied genuine satisfying assignment
and the short native Resolution proof of original formula, recovers
the original #SAT(F). This is #P-hard under standard polynomial-time
oracle reduction via #2SAT, not a parsimonious reduction claim.
Here every repair is satisfiable; one-clause critical assignment is
easy to find (witness constructed from deletion owner), counting
the entire repair fiber is hard.

For base H, every other block has s=0 when deleting a selected local
clause, because a true s otherwise forces t=1 and contradictory C
and all literals false. At least one s=1 by intact chain, so only
the selected block can be active. Counts:
* delete A: selected s=t=1, all C literals false, all other s=0;
* delete B: selected s=1,t=0, all C literals false;
* delete D_l: selected s=t=1, l true and all other C literals false;
  omitted guard would have had two choices when C true, so
  the affected copy's weight gets factor 1/2;
* delete an OR-chain clause: all s=0, unique chain break (earlier
  auxiliaries true, later false), all guards free.
All these give unique remaining chain extension and exactly one
opportunity to constrain (at most) one data copy. For each data
assignment, inactive guarded formula weight 2^{B_c k_c(x)} where
B_0=r,B_1=r(m+1) and k_c number of true original clauses.
Untouched copy arbitrary, affected copy summed over explicit
constraints listed above (positive nonempty fiber). After factor2
clears 1/2, every base deletion count is product of affected
weighted coefficients and untouched copy f_k counts in radix b=2^r,
with digits indexed k_0+(m+1)k_1. Same no-carry bound as ROOT2879.
Summing all digits gives A_total 2^n, summing digits at unaffected
copy k=m gives A_total #SAT(F), A_total>0. Exact ratio obtains
count without knowing affected fiber; clause owner explicit.

In strict3 padding with P binary clauses replaced, deletion of one
companion forces original D false (otherwise all base clauses
satisfied, impossible). Retained companion fixes v_D uniquely.
Other padding variables arbitrary, giving factor 2^(P−1) times
base repair count. If delete unchanged width3 clause, all padded
pairs must satisfy true base D and all their bits free, giving
2^P. Divide known factor; same radix ratio. Hence ANY strict3 clause
repair count hard, including chain or padding. Since every original
clause essential, all one-clause deletions are maximal satisfiable
subformulas (MSSs) and full H is unique MUS. Counting #MUS or #MSS
objects is a different problem (here #MUS=1).

This is relevant to proof-aware algebraic protocols: any supplied
short Res proof + arbitrary clause-removal analyzer that returns
EXACT ordinary model count of ANY such repair, even with a repair
witness, gives FP=#P. It also applies to exact multiplicity-preserving
repair rewrite plus efficient count recovery. This does not rule
out Boolean satisfiability-preserving DP or GKR; those need not
count a repair. No PNP independence, EF lower bound, or claim that
all proof-aware arithmetizations preserve critical-fiber volume.

CriticalRepair2883 checks native raw ClauseSat/CNFSat critical
deletion equivalence under ambient unsat, exact two-companion
padding and unique retained sign, and local truth conditions
erasing A/B/D. Independent exhaustive base actual 19-variable
fixture all 28 critical counts match weighted formula (including
positivity), and weighted radix recovery on 2,146 strict3 repairs
across three actual families. These verify local factor and
digit identities; full asymptotic construction/transfer is
external in ROOT2879 and this note.

## Primary novelty review and related known results

Erfan Khaniki, *Jump Operators, Interactive Proofs and Proof
Complexity Generators*, FOCS 2024, primary
https://ieee-focs.org/FOCS-2024-Papers/pdfs/FOCS2024-1oojWxXs5YAKfs3z3lBRMF/167400a573/167400a573.pdf .
Defined [[IP,P]] randomized implicit MA system: pair (C,C')
where C' truth-table encodes P-proof and C gives SC strategy
for correctness of C'. This is the reverse carrier direction
of Q_perf (ordinary explicit CR proof certifies perfect SC
acceptance), still probabilistic verification unless derandomized.
Theorem1.1 conditional iEF simulation from efficiently provable
average-case hard circuits. Theorem1.2 hardness magnification
under proof complexity generator hardness; Theorem1.3
simplified: exponential pseudo-surjective stretching g for EF
⇒ S₂¹ consistent with soundness and polynomial boundedness of
[[IP,Res*]] on true DNF. Def2.19 quantifies all disjunctions of
adaptive circuit exclusions, a.e. exponential P-proof hardness;
not ordinary OWF/P≠NP, not Q_trim. Theorem5.11 equates computable
jump operator notions to hard tautology generator and weak
Pudlak finite consistency variants. Our Q_trim is not a jump
operator that universally dominates P or produces hard EF
tautologies. These prior results distinct from Oliveira5.14
fixed-polynomial EF lower-bound unprovability, and no direct
ordinary PNP consequence. Prior Krajicek implicit proofs and
Arteche MA/iEF reviewed Z2875. No broad novelty of circuits
plus proof, randomized implicit certification or sum-check.

Goldwasser–Kalai–Rothblum *Delegating Computation: Interactive
Proofs for Muggles* STOC2008, primary
https://guyrothblum.wordpress.com/wp-content/uploads/2014/11/gkr08.pdf .
Thm1 log(S)-space-uniform circuits of size S and depth d have
perfect completeness, soundness 1/2, honest prover poly(S),
verifier (n+d)polylog S and communication d polylog S.
Thm3 every P language has public-coin protocol with perfect
completeness, soundness1/2, honest prover and verification
polytime, verifier logspace. Thus if actual supplied Res
proof π is part of input, validity of (F,π) is P predicate;
GKR gives efficient interactive prover even on H(F), no #P
assumption needed. This validates inspection of supplied proof,
not literal input-only clause-product contraction. An
additional ordinary deterministic proof of ALL random seeds'
acceptance is not provided by GKR theorem; don't infer short
Q_perf carrier or universal deterministic p-sim without that.
Czerner–Esparza–Krasotin–Krauss LMCS2026 primary
https://lmcs.episciences.org/18261 also proof-aware full DP
sum/cubic alternate as Z2867, not model-count preservation.

Critical assignments are classical in minimally unsat formula
study (e.g. Lauria's tree-like resolution paper), and counting
MUS/MSS objects well-studied, but not number of models of
one specified maximal repair. Peitl–Szeider 2023
https://repositum.tuwien.at/bitstream/20.500.12708/190257/1/Peitl-2023-Discrete%20Applied%20Mathematics-vor.pdf
structural minimal unsat and singular DP, not literal SC
count extraction. Bendík–Meel 2021 Counting Minimal
Unsatisfiable Subsets counts distinct MUS sets/projected
evidence models, not full # critical assignments for arbitrary
single deletion of a known MU formula. Search of primary
literature did not identify exact simultaneous properties:
uniform strict3 MU raw family, short explicit Res, every
first-coordinate literal SC derivative #P-hard, every
single clause repair #P-hard with supplied SAT witnesses.
This is a specific candidate contribution, not a proved
priority claim. Base MU/critical assignments, model counting,
radix methods, and proof-carriage themselves classical/known.

## Peer review: EF simulation upper route

Jeřábek, Substitution Frege and extended Frege proof systems
in non-classical logics,
https://users.math.cas.cz/~jerabek/papers/sfef.pdf ,
Prop3.3 circuit Frege p-equivalent EF; Lem5.7 proof p28
explicitly uses substitution circuit Frege for CPC p-equivalent
to CPC-CF. Classical logic only. From actual supplied EF proof
of reject-CNF UNSAT substitute each gate address by its
deterministic circuit output, gate identities become tautologies,
derive verifier acceptance on all field challenge seeds.
For Boolean prefix x_1...x_i define claimed residual c_i.
Perfect checks imply modular recurrence c_i=c_{i+1}(prefix,0)
+c_{i+1}(prefix,1) mod p and terminal c_V=P_F(x)∈{0,1}.
In substitution CF derive bound c_i≤2^(V−i) backward, reusing
child tautological bound line twice under substitutions 0 and1
(no copying entire preceding proof). Since p>2^V both child
sum and parent canonical residue are below p, no wrap and
ordinary equality follows. Forward from c_0=0 propagate both
child zero, then P_F=0 for arbitrary Boolean x, hence ¬F.
This is plausible uniform poly EF translation of SAME
Q_perf[EF] proof, not assuming another range certificate.
Requires concrete polynomial circuit arithmetic proof
identities (standard feasible binary modular arithmetic)
and gate substitutions, root separately constructs. For Q_trim
apply to chosen subformula, then original F follows trivially.
This gives upper EF p-simulation, not EF lower bound or
proof of object-arithmetic full SC soundness with probability.
Peer reviewed logical steps; no additional formalized full
EF compiler claimed here.

## Seal
7 fresh Lean outputs clean, no sorryAx; actual archived
PaperIPrefixCNF, Std. Native critical repair/padding lemmas
plus 19-variable brute counts, all 2,146 strict3 repair radix
checks. No commits/push.
