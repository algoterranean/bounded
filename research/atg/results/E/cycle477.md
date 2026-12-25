# E477 — The coherent bad-diagram problem has exactly binary-DNR oracle strength

Loop 30. Dependencies L468 (actual original ground diagrams), L460 (one-generator bad type), E469 (cofinal certificates), L436/PI89 (verified bounded interpreter and prefix agreement). The original native fixed quadratic L₂ and all actual clocks are unchanged. There is a new computability obstruction to a constructive model-building approach: even **assuming** that every finite ground diagram is satisfiable, no computable *coherent* sequence of their satisfying assignments can exist. Indeed, among oracle resources the ability to choose a coherent sequence is exactly the ability to compute a binary diagonally nonrecursive function, conditionally on stage satisfiability. This obstruction is proof/model-specific and does not rely on absence of a true uniform refuter.

## 1. Fixed bounded diagonal query in the original PV language

Fix an ordinary effective universal binary-output partial computation enumeration φ_i(x), with a universal deterministic machine U. Return a special default on a nonbinary halt. For a represented word v and standard binary numeral i, the PV term

    H(i,v) = simulate U(i,i) for |v| steps, freezing a halted run;
             return 1-b if a completed binary output b is found,
             and 0 otherwise

takes time polynomial in the explicit represented inputs (i,v). One may instead use an ordinary enumerated deterministic TM with the same universal semantics; the actual simulation overhead is absorbed into a fixed polynomial in |i|+|v|. The simulation cutoff, not a variable exponent, is supplied by the represented length. This is an ordinary PV defining term in the **original full unrelativized language**; it is not a new oracle symbol or a new axiom or a modification of the native SAT verifier.

Two facts of the specific bounded simulation are used:

* PV proves H(i,v)=0 or H(i,v)=1, since the fixed output gate of the defining algorithm is Boolean.
* For each actual standard i such that φ_i(i) halts with binary b after s actual universal computation steps, PV proves the individual sentence
      forall v (|v| >= s -> H(i,v)=1-b).
  To see this, instantiate the numerals for the fixed finite computation prefix of length s and check its actual successive deterministic local steps. The verified prefix agreement for equal code/input at increasing cutoffs implies that the frozen completed output is preserved at every larger represented bound. This is the same bounded array / freeze lemma used in E469; it permits arbitrary represented v, including nonstandard lengths. Alternatively verify the fixed prefix directly and use the ordinary bounded-length induction on later repeated terminal states. There is no premise that PV can verify termination of arbitrary ordinary machines, no uniform reflection step, and no appeal to a nonstandard machine being standardly total.

The numeral i indexes a real ordinary universal partial computation; even if L468's syntactic enumeration omits a convenience notation H, expand it into its fixed original PV defining term. The expanded syntax is effectively obtained from i. All its ground terms/equalities with the named generator z and constants 0,1 therefore occur in the L468 enumeration. The only additional information about z we need is already in the actual bad type: |z|>=s for every standard finite s.

## 2. Every coherent satisfying diagram computes binary DNR

A binary DNR function is a total d:N->{0,1} such that d(i) differs from φ_i(i) whenever the latter is defined and binary. Here choose a fixed standard acceptable enumeration of partial computable (integer-output) functions. No requirement is imposed on divergence or nonbinary outputs.

Suppose all L468 finite diagrams admit a coherent sequence of projected satisfying E,A assignments. Use L468's term quotient Hmodel, or evaluate the corresponding coherent equality truth directly. On input ordinary i, form the actual syntactic atom H(i,z)=1 and wait for its finite diagram stage. Read its assigned equality bit and output it as d(i). The atom is guaranteed to appear, with exactly one of the two possible Boolean values under the full quotient model. If φ_i(i)=b after s real standard steps, the individual PV theorem of §1 holds in Hmodel and its z satisfies |z|>=s. Consequently H(i,z)=1-b in Hmodel, so d(i)=1-b. This proves the DNR property.

In particular no computable coherent satisfying assignment sequence exists. Suppose d computable. There is then some standard index j whose partial computation on input x computes d(x), hence φ_j(j)=d(j) in {0,1}, contradicting diagonal nonrecursion. The same argument applies to any computable complete quantifier-free diagram of a PV model equipped with a named z of length exceeding all standard lengths, even without its bad-clock clauses. It is not a claim that PV has no nonstandard models. Rather, it is an explicit obstacle to obtaining one by a *computable compatible assignment* strategy for these particular named terms.

Notably, even if all C_N are SAT, ordinary exhaustive lexicographic finite SAT search computes one solution of each finite C_N independently. There is no contradiction: that independent sequence is not necessarily coherent, and the result shows it cannot be made coherent effectively. Likewise a computable sequence of finite assignments may converge pointwise without a computable convergence modulus (indeed the path upper bound below can be implemented with a halting oracle); no pointwise convergence with an effective uniform stabilization procedure can yield a coherent infinite diagram. The requirement of compatibility, rather than each separate finite feasibility test, is computationally expensive.

## 3. Conversely every binary-DNR oracle can choose a coherent path, conditional on all C_N SAT

This is an explicit reduction and does not assume the sought all-stage satisfiability.

Construct a recursive binary prefix tree from L468, whose levels are the first n Boolean variable IDs (ground equality and relation variables, before Tseitin gates). Assign stable effective distinct variable IDs by dovetailing all syntax for such variables. At level n test the constraints emitted during the first n stages/steps of the fixed constraint enumerator whose variable IDs are all below n. Require that the given n-bit prefix satisfies those constraints. The enumeration includes equality and full functional/relational congruences as well as all universal PV instances and bad-clock clauses. The test is recursive, checks finitely many records, and is prefix closed because the smaller test set is a subset of the larger one and earlier variable values agree. Every actual finite constraint is eventually checked: its output time and all its variable IDs are finite.

Assuming all L468 C_N satisfiable, every level of this binary tree has at least one node, because the finitely many tested constraints all occur together in some finite L468 stage and their values extend arbitrarily on irrelevant first-n IDs. Conversely any infinite path satisfies every constraint, and therefore computes the coherent projected assignment at each finite L468 stage; add its deterministic Tseitin gate values if needed. Proving level nonemptiness still requires the genuine consistency work and is **not** supplied by DNR.

We now give a direct DNR path algorithm (no black-box equivalence with PA degrees required). For a node σ with infinitely many descendants, let q(σ) be the effectively compiled index of the following partial computable program, ignoring its input:

    For increasing depth h:
        for b in {0,1}:
            if sigma-b has no extension in the recursive tree at depth h:
                halt with b.

A child having only finitely many descendants is detected eventually because the tree is binary and finite at each depth. Conversely an infinite child is never detected. At an infinite parent, at least one child is infinite. Thus if exactly one child b is finite, φ_q(q)=b and a binary DNR oracle chooses the other child 1-b. If both are infinite, the computation never halts and either bit works. (The case of both finite cannot occur at the given infinite parent.) The q compiler uses ordinary effective program parameterization of the finite word σ; the code of the concrete recursive tree is fixed. Starting at the infinite root and choosing child d(q(σ)) inductively yields a total coherent infinite path using only the DNR oracle.

Combining §§2–3 proves:

**Conditional exact oracle criterion.** If every concrete L468 C_N is satisfiable, an oracle X computes a coherent satisfying diagram (equivalently one of the corresponding presentations of the one-generator bad model) iff X computes a binary DNR function. The equivalence is about oracle ability to compute a diagram, not a claim that every diagram has exactly the degree of every oracle able to compute it. In conventional computability terminology binary-DNR oracle ability characterizes PA degrees; the direct reductions here suffice without invoking that characterization. In particular the halting set suffices to find a path once all stages are SAT, since it computes binary DNR by computing ordinary diagonal halting and choosing the opposite binary output if appropriate. Noncomputable oracle power is necessary, even though all finite feasibility questions are decidable by exhaustive search.

This remains true if extra true universal axioms are considered, provided the ground-diagram construction is still recursive and the original bounded simulation theorems and unbounded length type remain. It does not automatically extend to a nonrecursive axiom collection (e.g. the full true universal theory) because the recursive tree construction then needs additional treatment.

## 4. Implications for the current endpoint effort

Under ordinary truth of L₂, the L468 all-stage satisfiability target is exactly original bare PV₁ nonproof. A successful *uniform computable construction of separate finite satisfying assignments*, without any claimed compatibility, would prove that target by L468 and is not obstructed by this result. A separate approach that insists on computing a compatible chain of concrete finite partial PV algebras preserving their already fixed assignments must fail: its compatibility would compute binary DNR even before invoking the hard native clock constraints.

This pinpoints an algorithmic distinction in the proof-specific target. The native verifier's standard computation can remain fixed; no oracle is added to its language. The oracle resource belongs solely to the metatheoretic choice of a full infinite ground diagram. The same lower bound does not imply a computational lower bound on individual finite-stage SAT search or any EF proof-size lower bound. A proof of a structural invariant for stagewise feasibility, rather than a computable commitment to all earlier term values, remains a legitimate route. Conversely the ability to construct a compatible chain given an oracle that computes DNR does not prove the chain exists: §3 needs every actual finite stage satisfiable. Neither DNR existence, standard L₂/P≠NP truth, nor the external existence of genuine refuters implies that needed hypothesis.

There is no new original endpoint nonproof, no equivalence of fixed quadratic L₂ to full P≠NP, and no engineered consistency trap. The result gives the exact conditional computability strength of the *coherent diagram selection problem* that L468 separated from ordinary standard valuation, and rules out a concrete additional naive model-construction strategy.
