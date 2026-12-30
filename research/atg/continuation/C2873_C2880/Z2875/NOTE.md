# Z2875 — fixed-order perfect SC: one short proof per input length computes #P

## Main external theorem and exact limitations

Let Q_perf^fixed[P] be C2867's ordinary deterministic complete
proof-carried sum-check verifier with any fixed ordinary sound complete
CR carrier P for rejection-CNF, but require original fields queried in
canonical increasing original-variable order, not arbitrary rearrangement.
For every such P, polynomial LENGTH simulation of ordinary Resolution
by Q_perf^fixed[P] implies #P⊆FP/poly. This is stronger in nonuniform
count-circuit direction than the previous arbitrary-order prism
argument's pointwise NP exact-count certificate. The latter supplies
PP⊆NP∩coNP under size simulation; that continues to apply to the
fixed-order variant because fixed order is a special case (G2860).
No converse for a specified P is asserted.

Proof. Fix an arbitrary #P function f(x)=#{w:V(x,w)=1} with fixed
polynomial-time verifier V and fixed polynomial witness width m(n)
for inputs x of length n. Let H_n(x,w,g) be deterministic
polynomial-size native gate CNF for V(x,w)=1 with unique satisfying
extension in gate variables g for each accepting x,w. Ordinary
uniform time-to-DAG and Tseitin gate encoding, not formula-tree
unfolding. For manifest correctness include nonrestrictive clauses
[u,¬u] for every input and gate name so even unused bits appear
and are counted. Renumber all witness and gate indices to be
strictly after a fresh t, while x_1,..,x_n have first n indices.
Let G_n= [t]∧[¬t]∧H_n. It is an unsat native CNF of polynomial
raw length, with one-step Resolution refutation from contradictory
units. G_n depends on n only, not the actual x. Width≤3 for gates
(fan-in2 sufficient); if a strict-three definition is desired use
duplicated literals or balanced standard padding with known
multiplicity; here ordinary ≤3 includes units and no strict-three
claim. The original Q_perf proof checker allows native units;
the false clause polynomial product is literal actual input.

If length simulation holds, choose one polynomial-size Q_perf^fixed[P]
proof w_n of G_n (nonuniform existence sufficient), whose actual
deterministic prover circuit S_n, p and other fields are polynomial
bits. Given arbitrary x∈{0,1}^n, set first n field challenges equal
to its bits. Because order fixed, next query variable t, and remaining
Boolean suffix includes w,g. At each prefix, perfect acceptance
of ALL seeds forces honest next polynomial: any incorrect polynomial
has nonzero discrepancy of degree <p; choose a nonroot challenge
and recursively preserve false running claim until final rejection.
This argument works after ANY fixed prefix with currently true claim,
and perfect acceptance permits all field challenges via the
surjective seed map. Induct from true initial claim (G_n UNSAT).
Thus every reachable actual prefix yields honest message, not only
first message. At t round:
Q_{n,x}(z)=z(1−z) ∑_{w,g} 1_{H_n(x,w,g)}
         =z(1−z) f(x).
The unit contradiction causes earlier partial sums zero; no
formula rewrite, order adaptation or hidden witness advice.
At z=2 evaluate message, multiply by (−2)^−1 in F_p.
Field prime p>2^{number original vars} so residue is exact
integer f(x). This is polynomial computation in input x and
proof w_n, evaluating actual prover circuit on prefix x;
same advice w_n works for EVERY x of that length. Thus fixed
poly-time computation with polynomial advice, hence #P⊆FP/poly.
No need a uniform FP proof translator, no need EF prover circuit
itself to solve #SAT uniformly across n.

This nonuniform consequence DOES NOT follow from arbitrary-order
Q_perf on this family: a compiler may process t before x, or fix
w,g early, so common prefix extraction not available. G2860 remains
robust arbitrary-order pointwise count extraction. In fixed order,
the obvious padded-U deletion can indeed bypass count; original
literal arithmetization is essential. No #P lower bound for
arbitrary proof-aware alternate arithmetization or minimal UNSAT
cores. D2874/G2876 separately study essential clauses.

## Structural consequences

Under #P⊄FP/poly (recognizable circuit-hardness premise) OR PP≠NP
(which implies previous size obstruction), fixed-order ordinary
Res→Q_perf[P] transfer is standard true but independent in U_b
and sound contained theories by Z2803 exact size-simulation
classification. NP⊄P/poly implies #P⊄FP/poly; NP≠coNP implies
PP≠NP. None alone is asserted proven. P≠NP alone removes p-transfer
as C2867, not general size transfer. Even stronger relative
classification over EXISTENTIAL carrier choice:
  ∃ ordinary complete CR P such that Q_perf^fixed[P] size-sim Res
  iff NP=coNP and #P⊆FP/poly.
Forward previous exact-count→NP=coNP plus this common-advice
argument. Reverse: Cook–Reckhow grants some polynomially bounded
carrier P under NP=coNP; #P⊆FP/poly grants polynomial-size honest
SC prover circuits on all formulas (Arteche et al Lem3.2).
Rejection-CNF length polynomial in F,S,p; P then supplies
polynomial-size ordinary refutation. Thus Q_perf^fixed[P] itself
pbounded, not just simulates Res. In particular forward also
forces PP=NP; can replace NP=coNP with PP=NP in conjunction.
No converse for fixed carrier lacking proof-length guarantees;
no efficient construction claim merely from size.
For uncertified MA-style fixed-order SC, size-sim Res iff
#P⊆FP/poly follows same proof and known Lem3.2 converse, not
ordinary deterministic CR. No claim that Q_perf can prove
its own soundness in PV, or that power collapses conventional
P vs NP independence.

## Primary prior-art novelty review

Krajicek, Implicit Proofs 2004 [author PDF]
https://www.karlin.mff.cuni.cz/~krajicek/implicit.pdf and
https://eccc.weizmann.ac.il/eccc-reports/2003/TR03-055/index.html
introduces circuit specifying exponentially long proof plus another
ordinary proof certifying circuit correctness. Krajicek's later
[proof complexity generators](https://www2.karlin.mff.cuni.cz/~krajicek/prfsearch.pdf)
explicitly describes [P,Q] pair (α,β), circuit β whose truth
table is Q proof, P proof α that β computes Q proof. Thus
proof-carriage/implicit succinct verification is longstanding,
not new concept. Q_perf carries correctness of a succinct
INTERACTIVE prover by a refutation of all rejecting random seeds,
rather than local correctness of a succinct deterministic proof
table, but the general wrapper idea is the same spirit.

Arteche–Khaniki–Pich–Santhanam, From Proof Complexity to Circuit
Complexity via Interactive Protocols, ICALP2024
https://arxiv.org/pdf/2405.02232 Def3.1 (actual original SC
complete acceptance probability 1 and deterministic response
circuit), Lemma3.2 (if #P⊆FP/poly then SC pbounded).
Their §1 proof outline informally discusses circuit/proof lower
bound connection; proved theorem is that #P⊆FP/poly implies
pboundedness of SC, and via derandomization and reflection
strong iEF-based results (not this reverse size-transfer statement).
Their system SC is MA, not ordinary CR absent derandomization.
Our proof-carrying construction requires actual refutation of
rejecting randomness, guaranteeing ordinary deterministic CR
without derandomization but may not have short validity proofs.
The direction of our theorem is opposite to their main lower
bounds imply circuit lower bounds. No conflict with their
Pich–Santhanam barrier (we show size-simulation success implies
upper bounds, not all EF lower bounds imply circuit lower bounds).
No novel claim for implicit proof concept, sum-check, or their
Lemma3.2. Explicit shared-prefix family with EASY Res proof
and conditional ordinary transfer classification appears a
distinct derivation in visited sources, not exhaustive priority
review; precise novelty claim needs specialist scrutiny.
Czerner et al LMCS2026 proof-aware full Davis–Putnam uses sum
of asymmetric clause polynomials, not same literal product;
as C2867, no count obstruction for their alternate protocol.

## Lean and controls

UniformFamily2875 checks exact one-proof-per-input-length
and nonuniform advice sequence logic, all prefix correctness
from reachable bad-prefix rejecting extension.
AcceptFiber2875 uses actual historical native gate compiler
and predecessor Z2867 DAG, proves accepting evaluation yields
gate satisfaction and any satisfying extension with same seed
equals it on all allocated wires; contradictory units actual
UNSAT. This is unique fiber core, not formalized whole FP verifier
or #P class. PrefixContraction2875 proves finite field sum
count factor, extraction at two, canonical integer residue.
64 actual small raw CNF families, 256 Boolean prefixes,
4096 suffix fiber checks and 1280 exact contractions passed.
External argument includes actual uniform verifier-to-DAG,
proof production for trivial units, canonical renumbering and
root-bound prefix fidelity; no unsupported Lean verification
of these full algorithms or object theory syntax.

11 fresh Lean prints (3 UniformFamily,5 AcceptFiber,3
PrefixContraction), one axiom-free, all clean standard axioms,
no sorryAx. Replay in that order from archive Z2867 and pinned
Mathlib. No public push/commit.
