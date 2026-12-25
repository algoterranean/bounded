# L72 · The same finite test with two kinds of evidence

Cycle 72. L for PI and X review. Proposed proofs. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [paper](../../Geometry_and_Independence.tex) §§01–02, 57, 118–120, [L1](logic.md), [Z32a](../Z/cycle32.md), [PI-32](../../proofs/transfer.md), [PI-89](../../proofs/induction65.md). No separation premise. Ordinary v1, named run, inclusive deadline (|F|+2)², arbitrary satisfying answers. No free auxiliary oracle. Results concern existence of some selector, so poisoning an individual implementation with an unprovable condition cannot establish the desired nonproof.

## L72a · Audit of bare witnessing

For an open W_run in the stated first-order universal PV₁,

    PV₁ ⊢ ∀e ∃y W_run(e,y)
      iff some fixed unary PV term r has PV₁ ⊢ ∀e W_run(e,r(e)).

A counterexample would separate the two proof questions. Adjoin c and all ¬W_run(c,t(c)) for standard unary terms. In any model of these axioms take the substructure on c and its term values. This retains all universal axioms and open tests, hence refutes the first theorem. Therefore a proof yields finitely many terms covering c by compactness. Remove the new constant by generalization and use completeness. A PV term selects the first passing term by the open Boolean implementations, falling back to 0. By the finite conditional equations, case distinction turns the proved disjunction into one proved correctness assertion. Converse by existential introduction. In the marked convention invalid programs have the fixed witness 2. This does not place a preassigned bound on y. Polynomial bounds come afterwards from the fixed finite terms.

A finite family cannot be evaded by taking a different e for every term. Apply the first-passing term itself. If each finite family admits one program in some PV₁ model evading all its terms, compactness and the hull argument suffice. Requiring standard programs in the standard model at this step already gives NoRef₂, since every FP function has a PV term.

## L72b · A proof-independent propositional family

Fix the following effective list once, for instance by length and lexicographic order on a fixed finite syntax. No theorem prover or proof enumeration is used. Candidate i consists of two bit recursions on E and two output maps, returning a proposed marked pair Y_i and a proposed native trace Z_i. Here E is the two-sorted program of [Z32a](../Z/cycle32.md). Each tape has a term width p(|E|) and satisfies

    |U| ≤ p(|E|) and for j < p(|E|), U(j) ↔ θ(j,E,U restricted to positions < j).

Use all bounded-number formulas θ and all bounded-number bit definitions of outputs from E and the associated tape, with term bounds. Include zero widths. Extra unused high bits of strings are zero. Recursion sees only the prefix, including its actual last-one length. All syntactic output definitions can be eliminated in bounded-number formulas by replacing membership by the defining predicate and length by its last-one test. No search symbol remains.

For fixed standard d≥1 use the first d candidates. Let T_i check both recursions on the two **free** tapes supplied at slot i. Let H_i test Good(Y_i), the full native Trace(E,Y_i,Z_i,T) and failure of Succ(E,Y_i,Z_i), exactly as in L⁺. Put

    B_d(E,tapes) = OR over i≤d of (T_i → H_i).

A false instance requires all tapes correct and every candidate losing on the same E. Define C_{d,m} by bounded-number propositional translation with |E|=m and all tape fields of their full widths. To retain all leading zero patterns, give each width-p field p free bits and a final marker 1 and project off the marker before any test. This is a bounded-number bit definition. Arithmetic proofs use these projected fields or equivalently restrict quantification to tapes of length ≤p. Every such tape has a marked representative by comprehension. The standard size parameter m=|E| is the marked length including its final one. m=0 tests the invalid empty string. Follow Cook and Nguyen §7.2 for the other free string E and numerical bounds.

**Claims.**

1. Some d makes every C_{d,m} a tautology iff an ordinary uniform FP refuter exists.
2. Some d makes B_d provable on free inputs in V¹ iff PV₁ proves L₂.
3. In case 2, some d has a polynomial-time generator on unary m of extended Frege proofs of C_{d,m} for **all** m.

A falsifier requires unequal sides in 1 or 2, or case 2 without any such generator. The same d works from left to right in the implication from a B_d theorem to its proof generator. No reflection converse from 3 is claimed.

**Proof of 1.** For fixed d compute the unique tapes in order, take the first genuine exhibited failure and return its Y. Bounded-number loops, tape lengths and output widths are polynomial at fixed syntax. In the other direction any FP selector, with invalid-code defaults, can output the pair and its deterministic full failing trace in FP. A polynomial-time computation admits the indicated bit recursion by concatenating configurations in time order and checking each next configuration bit against earlier positions. Thus some fixed candidate wins on all truthful inputs. On a false tape an implication already holds.

**Proof of 2.** For the reverse direction start with PV₁ ⊢ L₂. By Z32a and PI-32 this gives VPV terms for Y and Z on free E with the universal full-failure matrix provable in VPV. This step uses witnessing of the original unbounded existential block. Translate those particular terms by [Cook and Nguyen, Lemma 8.39, equations (8.11)–(8.12)](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=197). In the conservative extension by VPV each graph is provably represented by a bounded-number bit recursion and an output map of exactly the enumerated kind. A term composition can itself be introduced as a function symbol by bit definition. The lemma uses actual definitional equations, including concatenated subcomputations for limited recursion. This is the point requiring internal correctness of the chosen terms. Their graph implications prove B_d for a prefix containing that candidate. Conservativity in the same lemma and [Theorem 8.38](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=196) descend the old-language theorem to TV⁰, hence V¹. For the forward direction V¹ supplies every one of the finitely many true tapes by bit recursion. Applying B_d to them gives a witnessed failure on any E. Generalization and Z32a give the PV₁ result.

**Proof of 3.** The formula B_d is bounded-number after eliminating definitions. Apply [Cook and Nguyen, Theorem 7.51](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=183) to get polynomial-time generation of G₁* proofs at the indicated free lengths. Each conclusion is quantifier-free. Hence [Theorem 7.48 and Definition 7.47](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=179) give the same conclusion for ePK, the extended Frege presentation used here. This argument replaces the extracted term by a fixed enumerated candidate among others. The conclusion formula contains no selected proof, prover or proof code.

**Cost and scope.** For d fixed all lengths and time costs are bounded by (m+2)^a for a constant depending on d, with a separate exponent for the proof generator depending also on the derivation. No uniform exponent across d is asserted. A failure of uniform ePK generation for each d suffices for bare PV₁ nonprovability. On a prefix whose formulas are all tautologies this is an actual proof-generation problem. If instead every d has even one nontautology, the stronger NoRef₂ already follows. If some prefix is valid, any later prefix is valid too. Establishing a size lower bound for one prefix cannot by itself exclude the easier larger prefixes. A lack of short proofs for all valid prefixes would suffice, but that route would demand genuine extended Frege lower bounds if a selector exists. Uniform generation failure is the weaker target. No separation of these criteria is proved.

## Check and next question

In [X72](../X/cycle72.md) the alternative self-reference test should allow guard output on all numerical codes or explicitly condition guard activity on validity. When applied to all codes, any first guard hit yields a code length at which the asserted proved correctness fails, contradicting standard soundness. Thus the selected implementation can change its proof status without changing the computed function. This does not evade the existential certificate in L72a.

The following finite check exhausts two one-bit tape candidates on two possible program inputs. It checks the scope of the free tape implications only.

```python
from itertools import product
n=0
for table in product(range(2),repeat=8):
    for e in range(2):
        tape=table[2*e:2*e+2]
        hit=table[4+2*e:6+2*e]
        assert all(any(u[i]!=tape[i] or hit[i] for i in range(2))
                   for u in product(range(2),repeat=2)) == any(hit)
        n+=1
print("prefix",n)
```

Expect prefix 512 in Python 3. Re-run python3 -B verify.py --lean from atg. Check every use of VPV witnessing, graph transfer, zero width and fixed d separately. A next test is to prove an obstruction to **uniform proof generation** on a growing family of prefixes which may already have correct standard selectors. Merely changing one candidate term to an unprovable alias leaves the covering family untouched. P ≠ NP ⇒ PV₁ ⊬ L₂ and P ≠ NP ⇒ NoRef₂ both remain open.
