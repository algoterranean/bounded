# A2822 — exact cut-frontier extraction and polynomially dense essential lengths

No BRCP/paid escape. Ordinary EF proof transformations for the actual A2814 polynomial-advice KPT proof source; not an arbitrary source normalization or unrestricted P=NP theorem.

## 1. Feasible extraction across a small literal dependency cut

Let the fixed KPT circuit disjunction at length n have ordinary EF proofs of polynomial length, as in A2814. Split it at a candidate prefix j into P and S, the disjunctions of all stages ≤j and >j. Partition the actual propositional primary inputs into prefix-only x, suffix-only y, and shared boundary b, so after literal circuit support analysis

    P=P_n(b,x), S=S_n(b,y).

The actual shared primary-input count, not the number of clauses or gates, is w(n). An extension-variable representation may reuse gates, but the gate definitions remain part of the circuit proof and no variable is silently fixed inconsistently. With an explicit circuit factorization of the two outputs, supported by polynomial EF identities, one may instead work with a smaller independent-variable separator if the full proof actually factors through it. Merely counting semantic outputs is insufficient.

**Feasible cut lemma.** Given an EF proof of P∨S of length L, suppose for each of the 2^w Boolean b=α either:
(i) there is an assignment β to the suffix-only inputs making S(α,β)=false, or
(ii) a supplied EF proof of P(α,x) of length ≤H.
Then there is an EF proof of P of size ≤2^w poly(L,|P|+|S|,H,w), with fixed polynomial overhead.

Proof: In case (i), substitute α and β into the given EF derivation, renaming extension variables to avoid clashes and retaining actual acyclic gates. S now has only constant inputs, so evaluate each gate in order, prove its output false and remove the suffix disjunct by Frege inference. This yields P(α,x), preserving its free x. Case (ii) already supplies this formula's proof. Lift each leaf proof to the implication (b=α)→P(b,x) by ordinary constant-restriction identities verified gate-by-gate and propositional inference; no expansion of shared subcircuits. Combine all leaves with the binary case-split tree on b. Each leaf proof and each merge has polynomial overhead; the tree has fewer than 2^(w+1) nodes. If w=O(log n), H and L polynomial, this is an ordinary polynomial EF proof. Given the actual listed β/leaf proofs, the transformation is constructive polynomial in explicit input + output size. The proof does not assume P is externally true.

Primary background: Krajíček, *Bounded Arithmetic, Propositional Logic and Complexity Theory*, Ch.4 (EF extension syntax) https://doi.org/10.1017/CBO9780511529948.005 ; Cook–Reckhow, *The Relative Efficiency of Propositional Proof Systems*, https://www2.karlin.mff.cuni.cz/~krajicek/cr79.pdf (substitution/extension). Only the elementary constant substitution and gate evaluation operations are used, not arbitrary substitutions on derived formulas with undischarged hypotheses. KPT advice prefix origin remains CK Def6.7/Thm6.8 https://www.karlin.mff.cuni.cz/~krajicek/steve.pdf.

Thus for a logarithmic-width split, the **only missing leaf proofs** are P restricted to those boundary assignments where S is itself a tautology. Conversely any short EF proof of P gives short proofs of every restricted P(α,x) by substitution. This is an exact proof-size equivalence at the boundary, not a requirement to prove every possible suffix. If S is falsifiable on every boundary, no extra proofs at all are needed. Under P=NP, the falsifiers for such S can be found by ordinary SAT search with polynomial overhead (there are polynomially many boundary assignments). P=NP does not supply EF proofs of the other restricted sections.

Apply to the *minimal tautological* prefix from A2814. Feasible cut extraction uniformly across n yields polynomial EF bounds for these prefixes and hence ordinary EF p-boundedness by A2814's actual candidate specialization and raw Tseitin argument. Therefore assuming EF not p-bounded excludes any hypothetical PV proof of D_poly with this source structure, even when advice has polynomial length. If all possible proof sources meet this condition, one gets conditional independence because standard D_poly is true by P=NP for a suitable decoder; no unrestricted source condition is established.

An abstract counterexample to arbitrary truncation, even at zero width, is P=A arbitrary tautology and S=(z∨¬z) on disjoint variable z. P is the minimal tautological prefix, while the full disjunction has a linear-size Frege proof by weakening. A polynomial proof-extraction theorem from that data would prove EF polynomially bounded. This construction is an abstract proof-complexity obstruction, not asserted to arise from an actual native SAT KPT source. It explains why small shared support alone or ordinary P=NP alone cannot be credited with the needed prefix proofs.

## 2. A different, weaker-in-length proof criterion at the *last* KPT stage

Fix one hypothetical PV proof of D_poly with r causal rounds. Let E be the set of lengths n at which the prefix through r−1 is NOT a tautology (empty prefix if r=1). For any n∈E, select a concrete falsifying history h of prior challenges. By causal dependence, fixing that history in the full already-short EF proof makes all first r−1 stages false constants and fixes the last advice. The remaining final-stage correctness proposition is now an actual one-candidate correctness circuit. The substitution proof is polynomial in n (and uniform if the falsifying history is efficiently available). Causality is essential: future challenge cannot change the previous candidates or their evaluated signs. This is native A2814 exactly at the last stage.

Let N_req(m) be the monotone fixed polynomial large enough to pay the literal raw Tseitin encoding of an arbitrary tautology A of size ≤m and all unit restrictions for A2814's evaluator. If E is polynomially syndetic in the following specific sense,

    ∃ C ∀ sufficiently large m ∃ n∈E:
          N_req(m) ≤ n ≤ (m+2)^C,

then ordinary EF is p-bounded: use the final candidate proof at this n, fix the unsat raw F for ¬A, evaluate the now-fixed g(n,F) and its invalid verification, derive ¬Val(F,a), and transfer back to A. This is polynomial in m even if selecting n or the prior history requires nonuniform information. The size theorem does not require every length to be extractable. The same conclusion holds when the union of E and lengths having the feasible small-frontier extraction from §1 is polynomially syndetic.

Consequently, under EF non-p-boundedness, for a hypothetical PV proof of D_poly and each fixed polynomial exponent C, there are arbitrarily large m with NO essential last-stage length in that window (otherwise EF p-bounded by the preceding argument; finite exceptions cost constants). Indeed on suitable EF-hard tautologies the entire window has an already-tautological strict prefix, and those minimal prefixes cannot all have short extracted proofs. This is logically stronger than merely asserting hard prefixes infinitely often: even an arbitrarily sparse family of feasible lengths suffices if the gaps are polynomially bounded. It identifies a precise further failure a genuine hypothetical native source must exhibit.

No claim E is syndetic, or that P=NP makes it so. Think of proof-source minimal prefixes as syntactic EF proof objects: ordinary algorithms can compute the index under P=NP but not compel their EF proofs. A proof-specific short boundary and suffix falsifier certificate (or dense essential lengths) would be a real path to the plain EF conjecture. None follows from standard solver existence or generic polynomial advice.

## Verification and scope

PrefixFrontier2822.lean imports actual PaperII raw Val. Boundary specialization and residual section semantics are checked, final-stage causality specialization checked, and the literal raw window negative verification checked. The EF proof transformation and polynomial gap theorem above are external exact metamathematics, not a new serialized EF compiler. No full native object-PV proof conversion, arbitrary KPT normalization or unrestricted conventional independence asserted. No public push.
