# Z2867 — exact certificate-based SC transfer, no derandomization; size obstruction

## Stronger theorem (external mathematical transfer, checked native components)

Retain literal clause-product sum-check of Arteche–Khaniki–Pich–Santhanam
[ICALP 2024](https://arxiv.org/abs/2405.02232) §2.3 and previous G2860
prism count extraction, which allows any original variable permutation.
Define ordinary fixed verifier Q_cert with proof (prime p, literal
permutation, deterministic succinct SC prover circuit S, ordinary
CR refutation π of rejection-CNF). Choose any fixed sound complete
standard CR verifier for π, e.g. actual Resolution or EF. No fallback
proof tag allowing direct Res proof of original F. The rejection CNF
is the gate-CNF for some random-bit history causing the deterministic
literal SC checker to reject (first claim zero; all degree, sum,
evaluation checks). Build it from standard uniform time-to-circuit
of verifier with F,p,order,S fixed; circuit's only free inputs are
the random seed bits (fan-in2 suffices). Reject malformed syntax,
invalid p (AKS or primality cert), bound p bit length polynomial
in F and p>2^V, p>D, where V distinct original variables and D
bounds every round degree as in original SC. Deterministic
prover circuit and coefficients must be explicit, so physical
verification is polynomial in entire proof/input size, including
π and circuit-to-CNF construction. No exponential expansion
of DAG; each gate receives fresh consecutive original numeric
address, all gate clauses written; raw unary labels cause at most
polynomial quadratic overhead in gate/wire count.

Take ceil(log2 p) bits per challenge and reduce modulo p.
This sampling map is SURJECTIVE: each residue 0..p−1 has actual
preimage of that width. We now require perfect acceptance for
ALL bit seeds, not a probabilistic estimate, so NO approximation
or derandomization is needed. Every field history can occur.
For genuinely UNSAT F, every honest polynomial exists (finite
truth table of previous challenge histories); a finite deterministic
prover circuit is available even if huge and perfect acceptance
holds for every seed. Rejection CNF unsat, so fixed complete CR
system has refutation. Thus Q_cert genuinely complete.
For SAT, initial zero false modulo p (count lies [1,2^V]).
If a false running claim or wrong first polynomial on UNSAT,
a nonzero degree≤D discrepancy has some nonroot because p>D.
Choose such challenge; false next residual persists unless
an earlier verifier check already rejects. Iterate through all
rounds until final direct evaluation rejects. Surjectivity
provides one rejecting seed. Rejection CNF satisfiable, no
sound π. Therefore Q_cert sound and every accepted proof
has correct first polynomial on UNSAT. This is a pure worst-case
mathematical argument, not approximate soundness amplification.

Previous G2860 native strict3 prism maps arbitrary 3CNF F to
known unsat G(F) with uniformly poly-size ordinary Res refutation
and any accepted literal SC prover first polynomial recovers
exact #SAT(F), including all possible first edge variables.
Consequently FP translator Res→Q_cert gives FP=#P. If merely
P≠NP (indeed FP≠#P), no such translator exists. Standard true
ordinary transfer ∀F,z(Res(F,z)→∃w Q_cert(F,w)) thus independent
in U and S₂¹(PV)+U by earlier Z2803 exact external witnessing
classification, and their compatible sound bare subtheories.
No promise-BPP=promise-P assumption now! Converse FP=#P⇒p-sim
for this proof-carrying variant NOT proved: generating exact S
does not supply short EF/Resolution proof of universal acceptance.

## Stronger size obstruction, independent even of U_b

Even a nonuniform polynomial LENGTH simulation Res→Q_cert (no FP
translator) gives for EVERY F polynomial-size Q_cert of G(F).
Guess it nondeterministically, verify complete native certificate,
compute its actual first polynomial and recover exact #SAT.
For every F proof exists; every accepted certificate yields same
true count. Thus graph #SAT is NP (equality), complement NP
(inequality), and threshold count≥k and count<k both NP by same
certificate. CountCertificate2867 checks this logic exactly from
the standard bridge and size transfer with poly preprocessing G and
Res proof. By parsimonious Cook #SAT counting (strict-three-variable
reduction needs known multiplicity corrections, already verified
G2860), PP⊆NP∩coNP, hence PP=NP=coNP. In particular NONUNIFORM
size simulation would collapse NP to coNP, and implies PP=NP.
Toda also gives PH collapse to NP under this stronger consequence,
though not needed. Thus under NP≠coNP (or weaker credible
PP≠NP), length simulation fails, and the ordinary transfer
sentence is independent of true universal-bounded U_b in
ordinary language (and contained compatible full T₂, not PA)
by Z2803 size-simulation classification. This is stronger than
the prior p-sim-only corollary. NP≠coNP implies P≠NP; mere
P≠NP does NOT imply NP≠coNP. No converse PP=NP⇒size simulation.
The deterministic certificate construction needs no derandomization
and uses no high-K/CR optimality, OWF or iO premise. It is a
proof-carrier modification of ordinary SC, not GJK reduction.

## Actual checked native layer and proof-aware scope

RejectDAG2867 builds chronological DAG of actual historical
PaperIPrefixCNF Gate clauses, not expression unfolding.
Gate evaluator updates one fresh index per operation, with only
earlier inputs allowed; preserves earlier bits; actual native
gateCNF satisfied by evaluated assignment and every satisfying
assignment is a fixed point. Reject CNF pins actual output
false and is satisfiable iff some actual marked raw native
witness represents rejecting valuation. FiniteSeed2867 verifies
all such valuations reduce to finite literal seed and exact
equivalence of no raw witness to all finite seed acceptance.
Full circuit extraction of the particular arithmetic SC verifier,
polynomial time encoding cost and chosen ordinary proof verifier
are standard external parts; the gate-to-native-CNF exactness is
Lean, not entire SC or object theory proof. CountCertificate2867
verifies exact graph/threshold witness existence and uniqueness
under actual exact extraction and bounded size simulation interfaces.
No soundness claim about fake arbitrary CR or gate programs.
100 deterministic finite actual raw encoding controls and 4700
valuations checked; controls are gate circuits with empty and
duplicate fanin, not full SC computational hardness evidence.

Primary alternative Czerner–Esparza–Krasotin–Krauss,
[A Resolution-Based Interactive Proof System for UNSAT](https://arxiv.org/pdf/2401.14996)
FoSSaCS2024/LMCS2026. Def6.2 uses sum of clause-falsification
polynomials with asymmetric literals B(x)=1−x, B(¬x)=x³ and
conjunction sum/disjunction product, not literal clause-satisfaction
product. Lem6.5 γ_x(a3 x³+a1 x+a0)=−a3 a1+a1+a0 tracks full
resolution, Lem6.6 cleanup maps degree≤6 to degree≤3.
Proposition6.8 is competitive with Davis–Putnam (full resolution
macrostep and cleanup, not arbitrary short general resolution).
No #SAT first-message identity for this alternative.
A compiler allowed certified subformula deletion can simply
discard F clauses in prism (the short Res proof used only U);
the counting obstruction depends on preserving original literal
clause product, not unavoidable for all algebraic prover systems.
Czerner proof-aware arithmetization and stronger iEF work are
prior art, no new universal EF lower bound. For a certificate
wrapper of that alternate protocol, need separately check honest
prover's choice of prime/final number modulo p and actual CR
certification complexity; don't infer same bounds. Prior
Q_SC randomized checker under promise derand remains valid;
one-sided promise-coRP=promise-P would suffice for perfect-accept
vs low-acceptance promise, not bare RP=P language equivalence.
Current Q_cert avoids all such assumptions.

No conventional two-sided P vs NP independence. Significant
ordinary proof-transfer independence, conditional on standard
complexity lower bounds P≠NP (p-simulation) or NP≠coNP (size),
using actual algebraic transcript information; no novelty
priority claim without specialist review. Standard proof system
carrier trick is known in spirit; exact prism reduction and
ordinary transfer/size consequence are the specific findings.

## Seal
17 fresh Lean prints (8 CountCertificate,6 RejectDAG,3 FiniteSeed),
ordinary axioms only, no sorryAx. Replay in that order (RejectDAG
uses historical PaperIPrefixCNF). No commits/push.
