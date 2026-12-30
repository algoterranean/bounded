# ATG Cycle 1143 — literature audit, exact threshold, residual certification gap

## 1. Prior-art audit of C1142

The C1142 local elimination argument is consistent with the standard
literature. In particular it must not be advertised as discovery of
the hierarchy-collapse phenomenon itself:

- Cook–Krajicek (2007) Theorem 3.5: PV-provable NP ⊆ P/poly implies
  PV-provable PH = BH.
- Zambella (1996), cited explicitly as Theorem 4.2 in Beyersdorff–Muller
  (2010), shows PV-provable PH ⊆ BH implies PV = S2.
- Jerabek (2009), *Approximate counting by hashing in bounded arithmetic*,
  Theorem 4.6 and Corollaries 4.7–4.8, gives the converse collapse
  implication; i=0 yields the standard provable NP ⊆ P/poly from
  PV = S2. The same conclusion is explained on p.2 of Beyersdorff–Muller.
- S2 = T2 as the union of the S_i and T_i hierarchy. Thus the
  provability of the standard circuit upper bound and collapse
  PV1 = T2(PV) are already equivalent at the PV base level, with
  the usual language expansions/translations.

C1142 gave a direct model-level proof of a more local statement:
every PV1 model with an internally existing correct SAT circuit for
each bounded input window satisfies all bounded induction axioms,
even without a fixed polynomial size bound on those circuits.
Atserias–Buss–Muller employ a related local circuit/quantifier-free
induction idea for NEXP in a second-order setting. Do not claim
publication novelty for this elementary local argument until
prior art checked more exhaustively.

The meaningful program-specific part is the composition with C1139's
meta-bridge for the *literal conventional terminal-record sentence* D:
a T-proof of D gives T-proof of a fixed-degree local SAT circuit
upper bound. This is different from provability of a named solver's
universal correctness formula, which is the standard scheme studied
in, for example, Bydzovsky–Krajicek–Oliveira Appendix A. The C1139
native compilation and full object-calculus audit qualifications
remain in force; C1142/C1143 Lean verifies supporting semantic logic,
not the whole object-theory proof.

## 2. Sharp provability boundary, conditional on the C1139 bridge

Let T be a theory within PV1 ⊆ T ⊆ T2(PV) with bounded axiom
closures as in C1139. Then T |- D implies T = T2(PV). Consequently
if T2(PV) |- D, for every such T we have
    T |- D   iff   T = T2(PV).

This follows in one direction from local elimination, in the other
from identical theorem sets. If T2(PV) does not prove D, no such T
proves it. Under standard truth P=NP and soundness, none proves not-D.
Thus the conditional classification for this exact sentence is:
(a) D is independent throughout the interval if the top does not
    prove it; or
(b) precisely theories strictly below the top cannot decide D
    if the top proves it. Theories equal to the top do prove D.

This does not claim existence of a strict hierarchy or a proof
in the top, and should not be confused with the classical equivalence
of collapse and provable nonuniform circuit upper bounds. A sufficient
condition under P=NP is a strict separation T != T2, as before.
In particular P=NP + EF fails to simulate WF gives such separation
for PV1 and S2^1 by WF soundness in BT ⊆ T2. Algebraic UENS_p
non-simulation gives a sufficient special case because WF simulates
UENS_p (Jerabek 2004 Prop. 2.15); no new algebraic lower bound here.

## 3. What ordinary EF non-polynomial-boundedness actually supplies

Under P=NP, TAUT is in P, hence a polynomially bounded Cook–Reckhow
proof system Q exists (one may use actual SAT-algorithm evaluation).
If EF is not p-bounded, EF does not simulate Q and is nonoptimal.
The classical Krajicek–Pudlak theorem then gives a polynomial-time
constructible sequence of EF-hard tautologies (Krajicek 2014, first
pages). For example the propositional translations of Q's soundness
are hard for EF: otherwise substituting a Q-proof and formula in
the reflection proof yields a polynomial simulation of Q by EF.
This is actual semantic truth, not T2-certification.

P=NP also implies polynomial-time proof search for *any fixed*
polynomial-time verifier once a polynomial proof-size cap is known:
ask SAT for existence of a proof of each length up to the cap and
recover its bits by prefix queries. Thus P=NP makes polynomial
(size) simulation and polynomial-time simulation equivalent for
Cook–Reckhow systems. No proof of the SAT oracle's correctness
inside T2 follows from the existence of this algorithm.

### Exact certified-hard-family characterization

For any theory T extending PV1 with the ordinary formalized
PV-to-propositional translation, consider:

(H) there is a polynomial-time constructible sequence of tautologies
    tau_n, with superpolynomial EF proof size relative to n, whose
    uniform tautologicity T proves;
(G) there is a Cook–Reckhow system Q, soundness provable in T,
    such that EF does not polynomially (size) simulate Q.

These are equivalent with standard encodings. Under P=NP one can
replace "size simulate" in (G) by "p-simulate".

(G) -> (H): use the standard polynomial-size propositional reflection
formulas for Q. Their truth is provable in T by the soundness theorem
and correctness of the translation. If they all had polynomial EF
proofs (in n), those proofs specialized to actual Q-proof/formula
encodings, plus feasible evaluation and modus ponens, give EF size
simulation, contradiction.

(H) -> (G): define Q to accept either an EF proof, or an index 1^n
whose algorithmic output equals the submitted formula tau_n.
The second witness is short (one can pad so |tau_n|>=n). This
proof system is complete via EF, and T proves its soundness from
EF soundness and (H). A polynomial EF simulation would give
polynomial EF proofs in n of every tau_n. Contradiction.

Taking T=T2, either condition suffices, with C1142, to prove D
independent of PV1 and S2^1 under standard P=NP. If they were equal
to T2, all T2-provable soundness statements would be PV1/S2^1
provable and EF would simulate all such systems. The equivalence
above does *not* say that all strict separations T2!=PV1 yield such
a proof-size gap; provability of a simulation is stronger than its
external existence.

A useful further sufficient case: EF not p-bounded, and some
genuine p-bounded Q with T2-provable soundness; in particular if
a *named correct SAT solver* is T2-provably correct (without assuming
PV1 proves it), use its proof system. This requires more than P=NP.
Under P=NP + EF not p-bounded, the analogous external Q and uniform
hard family exist, but T2-certification is the unresolved condition.

### Explicit obstruction to inferring provable soundness from actual soundness

Let H=forall x R(x) be a standard-true universal PV sentence
unprovable in T2, e.g. the consistency of a fixed effective
formalization of sound T2 (with a feasible proof-checker).
Given an actually sound p-bounded polynomial-time proof system Q,
construct Q_H:
- tagged normal proofs are exactly Q proofs;
- tagged exceptional proofs x certify a fixed non-tautology if
  and only if not R(x).

The verifier remains polynomial time. Because H is true, it has
exactly the same standard provable formulas as Q, and preserves
polynomial boundedness up to a tag. However a T2 proof of Q_H
soundness would prove H: instantiate soundness with the exceptional
proof x and the fixed false formula. T2 knows that formula is
false. Therefore T2-unprovability of soundness is guaranteed for
this equivalent implementation.

This demonstrates rigorously why actual p-boundedness, standard
polynomial-time decidability, and even standard extensional equality
of proof verifiers do not imply formal certification. It does NOT
rule out a different T2-provably sound p-bounded Q. The obstacle is
not solved by simply finding the hard tautologies more efficiently
or by a changed encoding. The analogous simple guard on an extractor
can output a false formula on an R-violation, so its standard hard
family is unchanged while formal tautologicity would imply H.

## 4. Further routes checked and why not continued here

- The exact EF–WF and EF–UENS simulation questions are open. The
  known implications (WF simulates UENS, pseudo-surjective generator
  if EF does not simulate WF) go in the direction used in C1142.
  EF non-p-boundedness alone does not supply a WF/UENS speedup.
- Stronger implicit EF soundness requires second-order theory
  V2^1 or exponentiation-related strength, not known within T2
  (Krajicek 2004). Importing its reflection as T2-provable would
  introduce an unsupported extra hypothesis.
- The standard EF lower bound results for PV1 named solver
  correctness do not establish the exact existential sentence D.
  BKO Appendix A expressly describes the named-solver conjecture
  and lists noncollapse and EF hardness as separate sufficient
  hypotheses. The general EF-hardness => fixed SAT circuit
  upper bound unprovability citation remains unsubstantiated
  by the available primary theorems (see C1140 and C1142).
- Algebraic representations or low rank of SAT certificates do
  not create a proof-system simulation separation. Use ATG for
  such a proof only if a genuine relative proof bound is obtained.

The missing proof is now explicit: to derive the desired
P=NP + ordinary EF non-p-boundedness result by the C1142 route,
one needs a new T2-certified EF-hard family, a direct separation
PV1 != T2 under those assumptions, or a different proof of
D-unprovability not relying on that collapse. We did not prove
any of these from the original assumptions. The new conditional
results with known, unresolved extra proof-complexity hypotheses
remain. Automatic loops are paused here rather than restarting
equivalent variants. C1139 should be independently audited before
publication of any exact-terminal-computation independence claim.

## Sources

- Cook–Krajicek 2007: https://www.karlin.mff.cuni.cz/~krajicek/steve.pdf
- Beyersdorff–Muller 2010, p.2 and Theorem 4.2:
  https://www.fmi.uni-jena.de/fmi_femedia/38918/advice-journal-final.pdf
- Jerabek 2009, Thm.4.6, Cor.4.7–4.8:
  https://users.math.cas.cz/~jerabek/papers/hash.pdf
- BKO Appendix A:
  https://www.karlin.mff.cuni.cz/~krajicek/consistency-lmcs.pdf
- Krajicek, *On the computational complexity of finding hard
  tautologies*, 2014: https://arxiv.org/pdf/1212.1789
- Krajicek, *Implicit proofs*, 2004:
  https://www.karlin.mff.cuni.cz/~krajicek/implicit.pdf
- Jerabek, *Dual weak pigeonhole principle, Boolean complexity,
  and derandomization*, 2004:
  https://users.math.cas.cz/~jerabek/papers/wphp.pdf
- Atserias–Buss–Muller:
  https://mathweb.ucsd.edu/~sbuss/ResearchWeb/NexpPpoly/consistency-full.pdf

## Reproduction
Lean 4.26.0: `lean CertificationGap.lean` passed 8 theorem
declarations, 2 definitions, no sorry; abstract relational guard,
family-extension, and conditional threshold logic. Python:
`python controls.py` passed 1,024 finite relational controls.
No complete proof-theoretic object formalization or GitHub push.
