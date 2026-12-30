# R2313 — A proof-sensitive rank barrier: constant-width resolution and fixed PV congruence can force exponential actual Val rank

## 1. What is new and why this is an actual proof-structure obstruction

ROOT2311 extracted low-rank additive clause error counts from arbitrary ordinary proof-generated 3CNFs, then identified small rejecting clause cores or low count variety as possible extraction targets. R2305 already showed that generic FP output size and small raw additive count rank cannot imply a fitting GLN phase. Here we strengthen that obstruction to **genuinely low proof complexity**: a uniform family of explicit constant-width Resolution refutations of length 5n inference steps has a unique Craig interpolant truth relation equal to the actual historical raw Val on unit-forced n-bit keys, whose matrix rank is 2^n over every field. The interpolating Boolean circuit is nonetheless linear size. Thus even feasible interpolation and a particularly weak polynomial propositional proof do not supply the desired arithmetic rank bound when the crossed query and witness inputs both belong to the shared interpolation variables.

This is a barrier to a proposed normalization step, not an assertion that every actual PV₁ proof of the original conventional P≠NP has this obstruction, nor a construction of such a proof. In particular KPT finite derivation of the original D refuter has additional global semantics. No unrestricted independence is obtained.

## 2. Literal source relation and local proof

For x∈{0,1}^n let F_x be the actual historical marked raw CNF consisting of the n unit clauses imposing y_i=x_i, using the historical unary variable indices. Exact actual Val(F_x,mark(y)) is 1 iff x=y for width-n witness y. The fixed native portfolio solver can physically check these raw formulas, and for an unlisted x the actual terminal NO packet fails Q against the genuine marked challenge x. This is the same literal source family as R2305's short-key counterexample; here a genuine proof structure is supplied for its exact validation predicate.

Introduce shared variables x_1,...,x_n, y_1,...,y_n; B-private d_i and t_i. Let A(x,y) comprise the 2n binary clauses

    (¬x_i ∨ y_i),  (x_i ∨ ¬y_i).

They are exactly y_i=x_i and therefore the unit-key Val relation. Let B(x,y,d,t) comprise 2n ternary mismatch implications

    (¬d_i ∨ x_i ∨ y_i),  (¬d_i ∨ ¬x_i ∨ ¬y_i),

and the OR-chain clauses

    t_1,
    (¬t_i ∨ d_i ∨ t_(i+1))  for 1≤i<n,
    (¬t_n ∨ d_n).

When d_i=1 the two mismatch clauses require opposite bits. The chain requires some d_i=1. Conversely if x≠y, choose any mismatch index j, set d_j=1 and other d_i=0, set t_i=1 iff i≤j. All B clauses hold. Thus existential B is exactly the complement of actual Val on this source family. The auxiliaries are honest finite witness selectors, not an UNSAT oracle.

A∧B has the following explicit O(n) resolution refutation of width at most 3. For each i, resolve A's first clause with B's first mismatch clause on x_i to obtain (y_i∨¬d_i). Resolve A's second with B's second on x_i to obtain (¬y_i∨¬d_i). Resolve these on y_i to obtain ¬d_i. This is 3n steps. Starting with t_1, resolve each chain clause first on t_i and then on d_i using the already derived ¬d_i to obtain t_(i+1), or the empty clause at i=n. This is 2n more steps. There are 5n inference steps, ≤3 width, and O(n log n) conventional I/O proof encoding bits (or polynomial with unary names). There is no Extended Frege assumption at this stage, and no feasible interpolation conjecture is needed for this proof's correctness.

## 3. Forced interpolant geometry and fixed ordinary equality proof

Any Craig interpolant C on only the shared variables x,y, in the direction A⇒C and C∧B unsatisfiable, must have truth value

    C(x,y)=1 iff x=y.

Proof: equal x,y satisfy A, so C must be true. Unequal x,y have a B extension as explicitly constructed, so C must be false. No alternative interpolant on the prescribed shared variable set escapes the truth table. The crossed row/witness matrix is thus I_(2^n), whose rational rank and rank over every finite field are 2^n. The arithmetic tensor representation is exact:

    C(x,y)=∏_(i=1)^n (1−x_i−y_i+2x_i y_i).

Each local two-bit matrix is I₂ and the full cross matrix is their Kronecker product. Consequently the arithmetic rank multiplies exactly, despite local width 3, short proof, linear-size Boolean circuit and a one-index mismatch witness. This is directly the GLN tensor/rank phenomenon on actual grammar-backed Val. Full exact rank does not depend on numeric coefficient height; any approximate half-phase lift must still obey R2297's and ROOT2303's stated rank–height bounds when their accuracy hypotheses hold. We make no rank claim for unrestricted approximate interpolants without those hypotheses.

A separate genuinely fixed first-order proof is available already in ordinary PV₁: for its bit function, equality logic alone proves

    ∀x,y,i (x=y ⇒ bit(x,i)=bit(y,i)).

This uses just equality substitution/congruence; the proof has fixed size independent of the external bit width. The equality antecedent itself has crossed truth matrix I_(2^n) on width-n words (use a fixed-width encoding, or mark bits to distinguish leading zeros). This illustrates the precise issue with assuming a fixed PV proof contains only bounded-width source terms/atoms and then treating that as a bound on crossed rank: even a single equality atom fails that inference. The resolution family in §2 independently provides full explicit propositional refutations of the corresponding equality/mismatch relation with local mismatch proof. We do **not** claim that §2 is the exact propositional translation of a full ordinary PV proof of the original D, or that the equality axiom entails an arbitrary native parser-correctness theorem internally. Lean checks these logical steps; the machine Val correspondence is tested against the native grammar separately.

Interpolant extraction and *crossed arithmetic rank extraction* are different. Feasible interpolation concerns small circuits in the common variable block. Here that block includes both x and y, and we further divide it between formula owner and witness owner. A small circuit in the shared block can implement equality and have exponential crossed rank. Even an unconditional feasible interpolation theorem for some restricted actual derivation of D would require a further communication or rank-budget theorem on that internal partition. Ordinary PV₁-to-EF translation does not justify it; for general EF feasible interpolation itself has known cryptographic obstructions (Krajíček–Pudlák 1998). This example already uses Resolution, so it does not rely on resolving that issue.

There is also an unbounded actual rejecting-core phenomenon in the same proof family, strengthening ROOT2311's semantic example with a local proof. Set x=1^n and earlier words y^(i) differing from x only at coordinate i. In the actual raw F_x the unique failed clause at y^(i) is i. Any rejecting core of actual raw clauses hitting all these prior words therefore contains every one of n clauses. The refutation of §2 derives ¬d_i uniformly with three steps for each i and the fixed equality congruence proof covers every i; neither gives a bound on the number of different ground clause indices across witness words. Proof-level variables and universally quantified indices cannot be treated as a fixed finite list of ground clauses. This is a precise obstruction to a naive finite-proof-size core extraction, though it leaves open special structure of a genuinely winning D refuter.

## 4. Positive, genuinely proof-sensitive target for actual rejecting clauses

A useful structural condition narrower than generic interpolation is the following. Let rows and previously tried witness words be the actual ROOT2303/ROOT2311 restart sequence after 3CNF normalization. For fixed width m, each prior invalid witness on row F must have at least one failed actual clause. Suppose an actual proof-derived communication protocol, with row owner holding F (and complete paid row/source state) and the other side holding the prior actual witness w, identifies a failed actual clause **to the row owner** for every such crossed pair. Other pairs need not be classified. Require the output to be one clause index in the row's actual normalized list. Suppose for every fixed row there are at most T distinct incoming/interaction transcript possibilities (e.g. an ordinary deterministic c-bit binary protocol gives at most T=2^c leaves; row-only computation is unrestricted once transcript fixed). Then, for this row, collect the clause indices produced by its transcript possibilities on actual earlier witnesses. At most T clauses; all are actual failed clauses on the corresponding pairs. They hit all earlier matching-width invalid witnesses. Apply ROOT2311's exact clause-core product theorem:

    # rows of this width m with such protocol bound T
       ≤ Σ_(k=0)^(min(m,3T)) binom(m,k).

The proof-derived transcript budget, not circuit size, controls clause-core degree. The conclusion is valid even if the transcript's decisions depend on the source's full actual physical Q histories; any data available jointly must be transmitted and paid, not silently given to both players. A protocol output at witness owner alone is not enough if the row owner cannot determine the actual clause index from transcript and row state. On the unit-key family of §3, the n singleton mismatches force T≥n (distinct row-side actual outputs), or c≥ceil(log₂n). This is a concrete checkable budget barrier for actual clauses, independently of how local equality was proved. It does not assert any ordinary KPT proof yields a protocol of the required cost or that the resulting polynomial feature dimension fits the same external port budget.

There is a robust extension if a proof-derived public-coin protocol may fail to identify a clause but never falsely reports a valid clause as failed: suppose each relevant actual pair receives an actual failed clause with probability at least α>0 over shared coins, and for fixed coins and row there are at most T transcript/output possibilities. Let L be the finite number of relevant previous-witness pairs across the sequence (or across the actual activated source universe). Independently choose K=ceil((ln(max(1,L))+1)/α) coins. For each pair its chance of missing all K choices is ≤(1−α)^K≤exp(−αK). A union bound over all L gives total failure probability <1 (L=0 trivial). Thus one common external list of K coin seeds works simultaneously for all pairs. Each row selects at most TK actual clause indices from the transcripts of these seeds on its previous witnesses. This yields the same graded bound with T replaced by TK. No output or row-side factors are asserted to be computable in FP; the existence is enough for the finite rank contradiction, provided the paid budget actually fits. The resulting polynomials are exact on the needed lower triangle, not phase approximations that lose p-adic precision. For activated rows rather than triangular ones, these cores may instead be used in an actual support-cover theorem only if the protocol covers **all** bad words in the activated rectangle. The proof-derived protocol hypothesis is the precise missing step.

## 5. Source context and bounded-arithmetic scope

- Cook and Krajíček, *Consequences of the provability of NP⊆P/poly*, JSL 72 (2007), Theorem 3.1 gives the universal/open Herbrand-KPT finite learner form. https://www1.karlin.mff.cuni.cz/~krajicek/steve.pdf#page=4. As in L2302, it applies to universally axiomatized PV₁ and true universal-open FP theory (as usual distinguishing the respective proof existence); the standard extracted learner is fixed finite ordinary FP but not automatically communication-simple.
- Krajíček, *Interpolation theorems, lower bounds for proof-systems, and independence results for bounded arithmetic*, JSL 62 (1997). https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/interpolation-theorems-lower-bounds-for-proof-systems-and-independence-results-for-bounded-arithmetic/F12076ADD221B77416830DFB41475A95. Feasible interpolation for Resolution concerns circuit estimates from proof size, not the additional arithmetic rank across the internal common variables required here.
- Krajíček and Pudlák, *Some consequences of cryptographical conjectures for S₂¹ and EF*, Information and Computation 140 (1998). https://www.sciencedirect.com/science/article/pii/S0890540197926742. Gives conditional obstructions to feasible interpolation for EF under RSA security; not a claim of an unconditional impossibility of feasible interpolation.
- Oliveira, *Meta-Mathematics of Computational Complexity*, sections 5.1–5.3 and proof-theoretic discussion. https://www.dcs.warwick.ac.uk/~igorcarb/documents/papers/Oli25-Survey.pdf. Standard PV₁ unprovability results and open complexity questions motivate caution about adding an unproved proof-normalization principle.

The interpretation of KPT, interpolation, rank of identity and resolution itself is prior standard mathematics. Our contribution is the combined concrete proof-sensitive counterexample on the actual source's literal native Val relation, the precise distinction between the full shared interpolant and crossed row/witness arithmetic rank, and the explicit paid rejecting-protocol/core bridge in the setting of the current actual restart matrices. We do not claim broad novelty for elementary proof-complexity lower bounds, communication complexity of equality, or generic interpolation; this is a diagnosis for the specific GLN attack.

## 6. Verification

Python constructs and independently replays the exact resolution trace (parents, pivot, resolvent) for n=1,...,100; actual marked raw Val crossed truth checked at widths 1,...,6; explicit B-private witness for every unequal pair, and local/chain impossible checks for equal pairs; genuine actual unique-failed-clause core examples; exact local tensor identity checked on all crossed pairs; actual five-tape historical Q packet checks on genuine positive and uncovered native portfolio rows. Lean nine local checks verify resolution soundness, mismatch unit, chain propagation/impossibility, equality congruence, forced interpolant implication, mandatory core membership and local arithmetic factor identity. Seven axiom-free, no sorryAx. Full matrix-rank, local communication core, and union bound arguments are mathematical, not formalized whole bounded-arithmetic proofs.

Final initial controls: 100 exact width-three resolution proof replays, 25,250 inference steps; 5,460 actual raw crossed Val/shared interpolation pairs; 21 unique actual rejecting core coordinates; 4 full historical Q packets totaling 766,126 bits; 5,460 exact local tensor checks. No broad PV₁ independence claim; no commit or push.

Additional final actual protocol calibration: 5,460 crossed unit-key source pairs checked with a public one-coordinate selector, whose fixed-coin row transcript has two possible replies and at most one actual failed-clause output; 5,334 invalid pairs covered by common paid finite coin lists at each width. This is a toy actual selector, not extraction from an arbitrary winning proof. The random seed existence argument is mathematical; controls use explicit verified lists.
