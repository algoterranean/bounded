# ATG cycle 1148 — protected minimization and an exact PLS model-extension threshold

## Summary and scope

Cycle 1147 obtained proof-certified negative coverage in a countably generated PV1 model and a conditional actual-terminal decider using minimum SAT witnesses plus an internal proof automatizer. This cycle addresses minimum witnesses: the ability to extend a true-universal PV model to a model of T2^1 while retaining arbitrary universal protected constraints is characterized by the computational question PLS subset FP. This is an application of the established Herbrand/PLS/induction correspondence; its relevance is the precise protected extension operation and length control in the research construction. It does not prove conventional P=NP independence from either bare truth scenario.

## 1. Universal PLS solver axiom

Use the standard PV language and U = all true universal PV sentences. A circuit-local-opt instance consists of circuits testing feasibility, computing cost, and proposing a neighbor, padded state length, and a supplied feasible initial state. Repair the proposed neighbor: accept it only when feasible and strictly lower cost; otherwise leave the state fixed. If the proposed initial point is invalid, use a default trivial instance. This defines an ordinary polynomial local search problem for every circuit input, with a polynomial-time checkable solution (feasible fixed point of the repaired neighbor). It is PLS-complete by circuit compilation of each standard PLS problem.

Assume PLS subset FP. A fixed polynomial-time solver S for the circuit problem exists, and its universal open correctness sentence Solver(S) is in U. We can also work with the finitely extended universal theory T=PV1+Solver(S), since all terms and circuit evaluations use its PV language. The proof below only needs this one solver axiom plus PV1, rather than all U.

## 2. One-step minimizing extension lemma

Let M be a model of T, and let Γ be any family of universal closures of open formulas with parameters from M that already hold there (for example, protected negative SAT instances). Work in the universally axiomatized theory

    T + Diag_qf(M) + Γ.

Let φ(x,p) be a Σ1^b formula with represented parameters p and a represented witness at x0. Use its feasible checker R(x,w,p) with bounded witness length. Restrict x<=x0; use a common PV term bounding the length of all feasible (x,w) pairs on this box, computed from x0,p. If no extension N satisfying this theory admits a least x with φ(x,p) on the box, then completeness proves in that same universal theory

    forall x,w [Feasible(x,w) -> exists x',w'
        (Feasible(x',w') and x'<x)].

The checker Feasible is open after PV expansion, witness strings are padded consistently, and x is the numeric cost. Universal-theory Herbrand extraction gives a fixed finite list of PV terms on (x,w) and finitely many named model parameters, such that on every feasible state in M at least one proposed (x',w') is feasible with lower x. This is a proof in the universal theory with the protected facts; the terms need not be descending on all standard inputs.

Make the repaired PLS instance whose initial state is the known feasible (x0,w0), cost x, neighbor the first candidate that passes feasibility and strict decrease, or the state itself if none does. This is one ordinary finite circuit instance inside M, from PV-feasible compilation of the fixed terms and actual represented parameters. The algorithm is a valid PLS problem also in the standard world because of the repair: no claim about semantic truth of Γ in the standard world is needed. Solver(S) gives M a feasible fixed point. But Herbrand descent proves every feasible state in M strictly improves. Contradiction.

Therefore an extension with a least witness x* exists, preserving every constraint in Γ. Retain just the PV hull of M plus x*,w*. Universal axioms and Γ descend; minimality is the universal assertion forbidding any feasible state of lower cost, so it also descends. Both newly adjoined words have length bounded by fixed polynomial functions of old parameters. Thus the extension is cofinal over M in numerical order. If M has the earlier length scale m, every new term value still has length <=m^k for some external standard k. We did not add exponentiation or an unrepresented long trace.

Note: this construction yields a minimum in the extension; it does not assert that S computes a global minimum in the original model. S is used only to eliminate a hypothetical uniformly descending Herbrand map.

## 3. Simultaneous minimization preserving the protected family

For countable M, repeat the preceding operation fairly for all Σ1^b formulas with parameters as they appear in the growing models. Whenever φ has a witness in a current model, extend to give it a least witness, and add the universal "no smaller feasible state" assertion to Γ for all future stages. Enumerate all formula/parameter/witness-bound tasks and revisit them, so an existential that becomes true later is eventually processed. For nonempty φ use its initial represented witness value as bound; minimization below that bound suffices for a global least.

Each stage is a model of universal T with all accumulated universal constraints, and the union is such a model. Every represented positive Σ1^b predicate has been given a minimum at some finite stage, and all subsequent extensions preserve it. Hence the union satisfies Σ1^b minimization, equivalently T2^1 in the PV language (the familiar minimization/induction characterization). This argument does not assume the original arbitrary extension maps preserve bounded quantifier truth; instead it explicitly protects the minima needed to transfer induction to the union.

The extension is cofinal; in particular, a single original polynomial length scale remains cofinal when it existed at the start. This is stronger than a bare compactness existence assertion about an unrestricted larger model.

## 4. Exact protected extension threshold

For standard computational classes the following are equivalent:

(A) PLS subset FP.

(B) For every countable U-model M and every family Γ of universal open-matrix constraints true in M using named parameters, M has a countable cofinal PV-language extension N satisfying U+T2^1 and Γ.

(A)->(B): Sections 1--3, since U contains Solver(S).

(B)->(A): Suppose canonical circuit PLS is not solvable in FP. For every finite collection of FP candidate solvers there are arbitrarily long instances on which none returns a valid solution. Otherwise their finite checked portfolio, with finitely many hardwired exceptions, would be a uniform FP solver. Use an ultrafilter on this family of finite constraints (including unbounded lengths) and its singly generated PV hull to obtain a countable U-model M with one represented legal circuit PLS instance a, but no represented valid solution. The relation Local(a,w) is open in the PV language. Protect Γ={forall w not Local(a,w)}. T2^1 proves totality of this particular canonical PLS search by Σ1^b minimization on the feasible states and cost, even for nonstandard input circuit descriptions. An extension as in (B) contradicts that axiom. Hence (B) implies FP solvability of the complete task and of all PLS.

This threshold is closely related to the known Buss--Krajicek characterization of provably total NP search in T2^1 and standard model-theoretic conservation arguments. We give a direct construction maintaining protected constraints and a polynomial length scale. A novelty claim for the general PLS-extension equivalence requires further comparison with that literature.

## 5. Application and exact remaining gap

Assuming ordinary P!=NP, Paper II provides a canonical U-model and a hard internally negative anchor A. Under the additional computational assumption PLS subset FP, the theorem now constructs a cofinal extension of this very model satisfying T2^1+U, with A still negative and with minima for every represented satisfiable formula. Thus one of Cycle 1147's two obstacles, minimizing extension, can be met conditionally with a concrete standard computational hypothesis rather than simply positing a model.

We can refine the chain to include the negative-formula processing in Cycle 1147: at a step for F, first ask if it can be made positive by a T-extension preserving all protected constraints. If so adjoin one bounded witness and then apply the minimizing extension operation; if not, relative Herbrand compactness gives a finite disjunctive witness reduction against the protected family. The polynomial scale is maintained and all minima are preserved. In the final model every negative F has such an obstruction certificate if we use a suitable proof system for the fixed base T=PV1+Solver(S): the standard Cook translation now uses EF plus certified propositional instances of the one fixed universal solver axiom. Its soundness is formalizable in T. This claim is at the paper/interface level. If instead using all U, the arbitrary true universal axioms are not an effectively checkable proof system and cannot be silently treated as EF axioms.

The remaining obstruction is substantive: protecting every minimum accumulates a potentially infinite family of negative formulas H=F and y<y*. A finite disjunctive reduction to the protected family is not automatically a reduction to the original single A. A certificate that lists arbitrary purported protected minima is not sound unless the proof checker can verify their protected status. Countable packing reintroduces the new-term closure problem, or needs a different uniform certification mechanism. Furthermore no uniform internal automatizer for the resulting relative proof system has been proved. In particular standard EF automatizability (if assumed) neither automates the stronger T-proof system nor certifies its correctness in arbitrary T-models. We have not combined both C1147 conditions in a single model.

The result is useful in both PLS cases: PLS not subset FP gives a concrete protected extension obstruction (a PLS instance itself), consistent with the geometric independence of the rank-one local-optimum example in C1105; PLS subset FP permits full Σ1 minimization while preserving arbitrary protected universal constraints. Neither case by itself settles the conventional SAT decision sentence. Geometric PLS local minima (Paper IV/follow-up) are relevant at this point, but no additional tensor variants are required to obtain this extension theorem.

## 6. References and verification

- Buss and Krajicek, An application of Boolean complexity to separation problems in bounded arithmetic (1994), https://mathweb.ucsd.edu/~sbuss/ResearchWeb/Si2Ti2sep/index.html ; primary paper https://mathweb.ucsd.edu/~sbuss/ResearchWeb/Si2Ti2sep/paper.pdf .
- Buss, tutorial on bounded arithmetic and PLS, https://mathweb.ucsd.edu/~sbuss/ResearchWeb/StPetersburg_BoundedArith_2016/talkAllSlides_Corrected.pdf (minimization and provable totality).
- Oliveira, Meta-Mathematics of Computational Complexity, https://arxiv.org/pdf/2504.04416 (PV extension and cofinal EF completeness); distinct from our protected minimizing extension.
- Krajicek, On the existence of strong proof complexity generators, https://www.cambridge.org/core/journals/bulletin-of-symbolic-logic/article/on-the-existence-of-strong-proof-complexity-generators/84EA24D938C0775C59BE4D54E5E645B5 (related U/Herbrand/PLS witnessing distinction).

Lean 4.26.0 checked seven abstract repaired-neighbor and finite portfolio descent statements in PLSMin.lean; all reports are free of sorryAx. Python exhaustively checked 9,852 finite repaired PLS systems, 20,806 feasible-state checks, and 8,000 finite candidate-portfolio cases. These do not formalize compactness, Herbrand extraction, the source-circuit compiler, nor the full object-theory proof.
 
Next: attempt to use the extension threshold while retaining a **single** negative anchor and a uniform sound Q checker (or establish a certified minimum extension under PLS solving plus a genuinely justified additional hypothesis). Analyze whether protected constraints can be replaced by proof-theoretically definable ones without dependence on an externally chosen list. No pause.
