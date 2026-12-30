# D2770 — actual certificate-program cost required of an unguarded separation proof

No BRCP, variants, full honest cuts, or paid markers. No new
credible premise proving general unguarded P≠NP nonproof was
established. The following is a direct necessary proof-source
condition using one fixed conventional SAT decider and real
signed SAT/EF certificates, independent of raw length growth.

## Fixed actual machine and conditional certificate cost

For a marked valid raw CNF F, a YES certificate is an actual
marked satisfying assignment checked by the old historical Val;
a NO certificate is an actual ordinary EF refutation of F in
D2538's fixed native grammar, checked by the original R2545
byte verifier (complete ambient soundness established R2561).
Reject malformed raw words directly. Standard completeness of
EF and soundness of the two verifiers ensure exactly one sign
is certifiable on each valid input.

Construct one fixed ordinary deterministic total SAT algorithm
A by universal length-stratified Levin search. At stage K,
enumerate all binary programs p of length ell≤K and simulate
each on the genuine input F for 2^(K−ell) steps, starting anew.
Check complete outputs for either signed certificate with the
above actual sound verifiers and halt with the first accepted
sign. Invalid programs are ignored. Any legal F has a finite
correct certificate and hence a program hardcoding it. Thus A
is total and correct, and standard polynomial-overhead compilation
to the native five-work-tape machine gives actual first-terminal
histories for all marked inputs. A does not receive d as input.

For any fixed K and ell≤K, 2^ell programs each have
2^(K−ell) simulation steps, exactly 2^K aggregate per
stratum. A stage costs (K+1)2^K simulated steps, all prior
stages at most (K+1)2^(K+1). Verification of output of length
at most 2^K, interpreter and tape bookkeeping impose only a
fixed polynomial overhead in n+2^K+2, where n=|F|. Therefore
if a program of length ell outputs a valid signed certificate
on this SAME actual F in t steps, stage
K=ell+ceil(log2(t+1)) includes it unless A already halted,
and, for one standard fixed c, actual elapsed

    tau_A(F) ≤ (n+2)^c (2^ell(t+1)+2)^c.

Every native simulation overhead and fixed constant may be
absorbed in c. Define Kcert(F) as the minimum over valid
certificate-producing programs of ell+ceil(log2(t+1)).
There exists a standard fixed c' such that

    Kcert(F) ≤ (d/c'−1) log2(n+2)−2
      ⇒ tau_A(F)≤(n+2)^d.

Floors may be inserted. This is conditional Levin
description-time cost for producing one of two actual
certificates, not Kolmogorov complexity of F itself.
Raw formula length can be huge while certification remains
cheap. A proof-history hint helps only if the program pays
for it or reconstructs it from F at its own time cost.

## Direct proof-source implication

Suppose a universal-open PV proof of ordinary unguarded
P≠NP in the explicit FP supplied-checker presentation
exists. Use the genuine unbounded Herbrand extraction as
in ROOT2759/D2762. Specialize its machine argument to A
and choose any positive degree marker d. The mathematical
teacher uses actual first-terminal records:
if tau_A(F)≤(n+2)^d, return genuine history, elapsed and
actual capped clock; on YES return a true satisfying
assignment to the z challenge, whereas on NO no satisfying
assignment exists. This falsifies the wrong-sign/failed-clock
matrix for every proposed wrong-answer witness. On untimely
F no timely terminal exists, so the student can win without
needing to identify the SAT polarity. Malformed marked F
are immediate NOs and unmarked proposals fail the guard.
The teacher need not compute its history in polynomial time.

Hence a winning actual finite source must reach some marked
F on this particular honest teacher play on which A is
untimely. It follows that its reached F has NO genuine
signed certificate-producing program inside the displayed
conditional Levin budget. The same proof holds regardless
of lengths of F or earlier teacher histories; no full
length cut or artificial LogLog marker is being invoked.

In particular any finite source class whose reached proposals
admit cheap correct certificate programs is defeated.
For a concrete example, if all reached proposals belong
to a fixed finite union of recognized SAT classes with
uniform polynomial signed-certificate algorithms (e.g.
Horn unit propagation yields a witness or an explicit
resolution refutation convertible to EF, similarly
2-SAT reachability), a fixed program executes the method
from F in polynomial time. Kcert(F)=O(log(n+2)), so
for all sufficiently large d it is timely regardless of
raw input growth. This condition requires genuine
positive/negative certificates, not a semantic assertion
of a fast decider with no certified negative branch. A
source-specific fixed decoder with a proof-bearing hint
of ell charged bits and time t obeys exactly the same
inequality. No theorem making arbitrary PV source terms
fall in these classes is asserted.

This is a direct necessary proof-source condition; it
does not establish a positive model, or ordinary
unprovability of P≠NP from a generally accepted new
premise. A proof-specific obstruction is obtained for
the explicit FP supplied-checker matrix. Transport to
the literal relational Paper V D requires the justified
old proof translation, not mere standard equivalence.

## Relation to recognized proof complexity

Carmosino et al., Student-Teacher Constructive Separations
and (Un)Provability in Bounded Arithmetic: Witnessing the Gap,
ECCC TR25-045, https://eccc.weizmann.ac.il/report/2025/045/
develop standard constructive separation strategies
from bounded proofs and impossibility of generating
high time-bounded Kolmogorov strings by certain
student-teacher games. Their results do NOT give our
missing implication: at a timeout winning move the
student outputs only F and wins via absence of a
timely Term. It need not output any certificate with
high Kcert, so it has not generated a high-K string.
Unbounded teacher replies on earlier solved inputs do
not cure this missing output. An actual theorem forcing
the extracted source to produce, or efficiently extract,
a signed certificate on its timeout branch would be a
separate and highly substantive normalization requirement.

Krajicek, A note on SAT algorithms and proof complexity,
https://www2.karlin.mff.cuni.cz/~krajicek/sat.pdf ,
links proof complexity lower bounds to hard instances for
algorithms with short proof-system soundness statements.
Our fixed machine instead uses the actual externally
sound checkers and universal certificate-program search
on both signs. EF length lower bounds alone do not rule
out the constructive refuter above or imply the opposite
P≠NP nonproof polarity. The obstruction says what
source-specific proof-producing capability would suffice,
not that P≠NP, OWF, PH noncollapse or ordinary proof
hardness guarantees it. No fast-SAT honest-cut theorem
is repeated.

## Checks

CertSource2770.lean checks five finite arithmetic and
logical declarations (1 axiom-free): exact stratum
budget, own-program stage payment, timely-correct
terminal kills failure matrix on both signs, winning
requires untimely, and exclusion of paid program.
All clean ordinary axioms only, no sorryAx. Universal
simulation clock and actual native compilation are
external standard mathematical arguments, not a new
machine-verified implementation.

controls.py uses a tiny toy program language and actual
literal positive and negative certificate outputs from
D2746. Original old Val accepts the positive witness and
the original explicit EF verifier accepts the 12,519-bit
negative proof; cross-target substitution rejected.
The first paid stages are 4 (5-bit positive certificate)
and 16 (12,519-bit negative certificate). Exact aggregate
schedule arithmetic is checked for 1,326 strata.
The verifier calls are actual but the toy program output
cost is its print length, not physical native runtime;
the fixture is not a universal machine implementation.
No general claim of SAT proof nonprovability. No push.
