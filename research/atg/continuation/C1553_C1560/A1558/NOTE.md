# A1558 — Nondeterministic negative-only conditional replay certificates suffice under NP≠coNP

This substantially weakens ROOT1551's polynomial-time conditional source factory requirement. It is a proof-specific *existence* criterion, with no deterministic extraction, success probability, uniqueness, or coverage on satisfiable tuples. The source certificate checker must retain genuine old-Q native semantics. Arbitrary ordinary PV proof source construction remains open.

## A1558.1 Fixed actual source and sound conditional verifier

Let P be a fixed purported finite ordinary E collapse derivation as ROOT1551, with exact original native Q, actual same-code physical records, separate positive witnesses and coherent complete-pair Skolem assignments throughout the finite DAG. For a tuple X=(X_1,...,X_k) of legal raw CNFs, write c(X) in {0,1}^k for genuine standard SAT membership. Fix standard k≥1.

A sound polynomial-time verifier V_P(X,b,π) accepts only actual conditional replay certificates, in the precise ROOT1551 sense:

    V_P(X,b,π)=1  ⇒  [c(X)=b ⇒ ∃e,u,ζ Pass_P(e,u,ζ)].

All constraints on original checker and finite source replay are inherited. In particular the right side is false for every X if P truly is a finite ordinary collapse proof. In that event every accepted b differs from c(X). We make no assumption that V verifies actual SAT of X; hypothetical witnesses to positive slots may be handled by conditional source proofs, negative clauses by checked witness transports, or an independent sound certifying proof system. Soundness is an external mathematical premise, not ordinary PV reflection.

**Negative-only totality (NCT).** There is a fixed polynomial B such that for every all-UNSAT legal tuple X, some b,π with |π|≤B(total raw length) passes V_P. No totality condition on any tuple containing a satisfiable formula. No method to find π is asserted. Neither the chosen mask nor proof witness must be unique. The verifier itself must be polynomial-time in explicit input length. No arbitrary independent input family needed if the structured special case in §3 suffices.

## A1558.2 Explicit constant-arity wrong-mask pruning

Here is a relativization-free combinatorial proof; no inference that a nondeterministic comparator can be evaluated deterministically. For a nonempty finite list of residual CNFs F_1,...,F_m, keep track of only whether their disjunction is satisfiable. Set L=2^k−1. When m≥L, select L entries and assign distinct nonzero k-bit labels a_i (all nonzero masks). For each bit j construct actual legal marked raw query

    X_j = OR_{i with (a_i)_j=1} F_i.

Each is a genuine disjunction, built by disjoint variable renaming and selector guards, with marked witness lift/projection. These queries have polynomial raw size for fixed k and polynomial-size residuals. They may be highly correlated.

Suppose the verifier accepts b,π and P is a collapse, so b≠c(X).

- If b=0^k, some X_j is SAT, hence some selected F_i SAT. Correctly return SAT for the original disjunction.
- Otherwise remove the unique selected F_i with a_i=b. Removing it preserves satisfiability of the whole list. Indeed, if only that F_i were SAT, c(X) would equal its nonzero label a_i=b, contradiction. If there is another satisfiable entry (selected or not) there is nothing to prove. If the whole list was UNSAT, it remains so. This does NOT require that a forbidden mask identifies a false formula; the selected removed formula itself can be SAT, provided another is SAT.

The argument treats any accepted wrong b, including repeated queries with different accepted masks. No fixed comparator function or memoized choices necessary.

## A1558.3 Theorem: negative-only certificate existence rules out a purported ordinary proof

**Theorem.** If a fixed finite source P admits sound V_P and NCT, then under NP≠coNP P cannot be a genuine ordinary E collapse derivation. The same argument applies to a purported universally winning KPT learner in place of P, whose Pass is its actual finite all-pass interaction.

Proof by contradiction. Assume P collapses. Design an NP verifier for ordinary UNSAT using its polynomial translation to the raw language (malformed inputs handled directly).

On input F, maintain the list of residual CNFs resulting from assigning variables, initially F. At each stage of the usual disjunctive self-reduction, expand each surviving residual into its two assignments to the next original variable, preserving existence. Before and after each expansion prune while at least L entries remain, using §2. At each pruning call nondeterministically guess b and a bounded π, verify V_P, reject this branch if verification fails. Reject this UNSAT-verification branch if b=0 (which would prove SAT). If list empties, accept UNSAT. At the final variable assignment all residual formulas are completely specified; accept UNSAT iff none evaluate true. For k=1, L=1, the initial pruning simply asks a one-bit question and either removes the singleton or certifies SAT.

For fixed k the maintained width after pruning is <L, and each expansion at most doubles this bound. There are O(number of original variables × L) pruning calls (plus initial), each with polynomial-size raw disjunction inputs and a fixed polynomial certificate bound. Residuals can be formed by substituting bits or appending units to the original raw CNF; disjunctions are ephemeral query formulas, never recursively expanded as residuals. Raw indices padded or unary do not affect polynomial size. Thus the total nondeterministic trace length and verification time are polynomial in |F|.

If F is UNSAT, every residual and every queried disjunction is UNSAT. NCT provides at least one certificate at every pruning call. Since P collapses, all accepted masks are nonzero on these tuples. Some complete nondeterministic branch therefore prunes and reaches a final UNSAT verdict, accepting.

If F is SAT, every certified removal preserves existence by §2, and every zero-mask event rejects the UNSAT branch correctly. Invalid/missing certification also rejects. No branch can accept: an empty or entirely false terminal list would contradict the maintained invariant. Hence UNSAT∈NP, implying NP=coNP, against the premise. QED.

The weaker structured NCT on just k-tuples of these actual disjoint-guarded ORs of L or fewer residuals of one arbitrary UNSAT input is enough. Even existence of one polynomially certified full pruning trace per UNSAT input suffices. No totality on arbitrary legal UNSAT tuples outside those traces is needed. This is useful for source-specific construction: queries have common-generator correlated residual structure, rather than arbitrary independent hard SAT keys as in ROOT1551. It also works for variable k bounded by C log(n+2), if k is computed in polynomial time from the original input length n, the certificate size bound is uniform in k and raw query length, and the source verifier accepts tuples of this arity; then L≤poly(n). No circular arity definition from the output query length.

Under P≠NP alone this argument establishes only NP=coNP from the alleged collapse and NCT; it does not contradict P≠NP. NCT plus NP≠coNP or PH noncollapse is an actual sufficient restricted proof noncollapse criterion. We do NOT assert unrestricted PV₁ independence or that arbitrary source P admits NCT.

## A1558.4 Consequence for ATA/source certificate route

ROOT1551 required poly-time extraction of a verified forbidden mask under P≠NP or an inverse-polynomial accepted probability under NP⊄P/poly. Here only existence of one polynomial-size *actual conditional replay certificate* on each relevant all-negative structured tuple is needed. An exponentially sparse successful coefficient (even one successful candidate) can suffice, without any efficient extraction or sampling, as long as:

1. The candidate is a uniform polynomial-bit descriptor of a true conditional source certificate, not a huge amplified tensor-power object.
2. Its checker is FP and sound for the actual finite source Pass implication on arbitrary raw X, including physically genuine native records and consistent exact-pair replies. It may rely on externally justified sound axioms, not the truth of a current/future Q conclusion.
3. The mathematical existence proof holds at every required negative structured tuple, or produces one complete certified pruning path for each UNSAT input.

Thus a strict arithmetic nonvanishing/existence estimate such as ROOT1479/Z1541 need not be accompanied by modular recovery of the descriptor to derive a contradiction from NP≠coNP. Nor must it identify the true SAT vector. But nonzero tensor mass must genuinely imply existence of an accepted polynomial-size *base* certificate; arbitrary signed summation or unsupported witness encoding is not enough. This theorem avoids the easy-window route and provides a concrete weaker goal: show negative-only source certificate existence for common-residual disjunctions generated from one arbitrary UNSAT formula.

There is an exact barrier to a trivial all-mask coverage argument. If P collapses and V_P admits certificates by proving conditional antecedents outright false, then providing those certificates for one fixed nonzero mask on all-UNSAT raw inputs can amount to UNSAT proof hardness itself. The theorem shows any complete bounded certificate path of this kind supplies an NP proof system for UNSAT. Thus NCT cannot simply be assumed from the fact that the negative tuple really is UNSAT, or from availability of unbounded formal proofs. NP≠coNP forbids a genuinely complete bounded negative source certificate factory for a real collapse. We must derive the family-specific bounded existence from the putative source syntax, arithmetic estimates or structural witness transports. No such general derivation is currently known.

## A1558.5 Checks and relation to prior art

ROOT1551 cites Ogihara's *Polynomial-Time Membership Comparable Sets*, Rochester Technical Report 552 (1994), primary author report landing page https://hdl.handle.net/1802/629 and SIAM J. Comput. https://doi.org/10.1137/S0097539793258131. The report abstract verifies deterministic membership comparability results. The present negative-only nondeterministic argument is supplied explicitly above (not claimed to be a theorem stated in that report). The constant-width OR pruning is a self-reduction argument, not an assertion that nondeterministic comparators lie in FP. No broad novelty claim for pruning alone; the contribution to this project is the precise weakening and its actual source/ATA interface.

Exhaustive Boolean label/prune checks and actual marked raw disjunction controls below verify finite combinatorial steps, including outside-list positives and nonzero-mask removal of a SAT entry while another survives. Lean checks local implications, not the unbounded complexity argument or original native compiler. No commit/push.

Executed fresh totals: 984,884 truth/exclusion prune cases, including 458,934 removals of a SAT entry with another surviving SAT; 480 actual marked raw disjunction checks; 1,440 complete adversarial-mask self-reduction runs. Four Lean lemmas replayed, no sorryAx (classical choice/standard axioms in two local equivalences). Scope restricted to the finite logic; no full Lean formalization of NP complexity or physical replay.
