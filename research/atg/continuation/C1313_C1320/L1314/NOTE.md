# L1314 — Undecidability of exact history-safe term normalization and ground proof production

**Status.** Two precise limitations on source-grammar normalization, and a positive syntactic endpoint for any successful global proof rewrite. Semantic existence of a history-safe equivalent to an arbitrary ordinary LPV Boolean term is not recursively enumerable; existence of a **PV-provably equivalent** safe term is undecidable even for Boolean output with a fixed proof of its range. These are arbitrary explicit response-word equivalence results, not impossibility of global proof rewrites of the actual old negation. Also, a genuine normalized counterexample can refute a purported ordinary PV proof syntactically by ground valuation, with no universal native compiler soundness axiom inside PV. No new independence assumption or remote changes.

## L1314.1 — A non-r.e. semantic safe-normal-form problem

Use the precise suffix-locality class proved in ROOT1311: a fixed safe-recursive word term with designated history input h in a safe position and all normal inputs s containing earlier causal data only, has the property that for any fixed s a Boolean (or any fixed bounded-length) output depends on at most a finite fixed suffix of h. More generally the suffix bound is polynomial in |s|, for each fixed term. This is the consequence of Bellantoni–Cook safe composition and recursion on normal arguments that ROOT1311 established. We use only that consequence, not completeness for arbitrary safe arguments. Work with marker-preserving binary words, so their leading payload bit is independently variable even at a fixed long length.

For a deterministic finite machine M running on empty input, construct the fixed ordinary LPV Boolean function

    f_M(s,h) = if M halted within |h| steps then leading_payload_bit(h) else 0.

Use 0 on empty payload. The unused normal parameters s can stand for e,u and earlier causal data. A bounded simulation for |h| steps takes polynomial time in explicit |h|, uniformly from the finite table of M, so there is an effective ordinary PV term definition. A Boolean-valued conditional with explicit 0,1 branches has an ordinary PV proof that its output is 0 or 1 (independent of M's actual termination). The input h is not required to be a genuine trace for this term-equivalence question; ordinary Herbrand variables range over arbitrary reply words before any Q guard is applied.

If M never halts, f_M is the constant zero function, certainly semantically equivalent to a safe term. If M halts at time T, fix any normal s. A candidate root-safe equivalent has a finite suffix bound B(s). Take equal-length words of length >max(T,B(s)+1) with identical right suffix of length B(s) but opposite first payload bit. The normal arguments, lengths and fixed suffixes agree. The safe Boolean outputs must agree, but f_M outputs opposite bits. Thus no safe equivalent exists.

Consequently the set of Boolean FP/PV terms semantically equivalent to some history-safe term is not r.e., by effective many-one reduction of nonhalting on empty input. This rules out any complete effective enumeration/recognition scheme for **semantic exact equivalence** to the ROOT1311 safe-input class on arbitrary explicit records. It holds even restricting inputs to terms with explicit Boolean output-range proofs. It does not assert that a genuine raw record can vary with the same e,u,F: actual deterministic histories are unique. The reduction uses abstract words, not pairs of contradictory genuine same-code histories.

An algorithm can of course conservatively recognize a syntactic safe fragment, or return partial answers on favorable terms. The theorem says only that no r.e. class of sound certificates can capture every semantically safe-equivalent term under this exact equivalence specification.

## L1314.2 — PV-provable safe equivalence is undecidable, even with range certificates

The preceding direction does not establish anything about PV-provable equivalence in the nonhalting branch: PV may not prove that a particular M never halts. Reverse the gated output:

    g_M(s,h) = if M halted within |h| steps then 0 else leading_payload_bit(h).

If M never halts, g_M equals the leading bit throughout, so no history-safe equivalent exists by the same finite-suffix proof. In particular no such equivalence can be ordinarily PV-provable, by standard soundness.

If M halts at a fixed time T, g_M is **PV-provably** equivalent to a safe finite-pop function G_T(s;h): output 0 for |h|>=T, otherwise the leading payload bit (0 for empty). This uses only a fixed finite number of safe pop/predecessor operations, safe bit test and conditional; after at most T pops one either determines the short word completely or knows the word has length at least T. No normal recursion on h is required. T is a finite constant in the source term and proof, not necessarily effectively bounded from the original M description.

Here is why the equality in the halting branch has an ordinary PV proof, not merely semantic equivalence. Implement the simulated configuration c_M(h) by recursion on notation

    c_M(empty) = initial
    c_M(h·b) = Step_M(c_M(h)), b=0,1,

with a finite standard representation of state, heads and two tape sides as words, and with halting configs absorbing. One transition has fixed finite case analysis, appends/deletes at most one cell per tape side, and preserves absorption. Configuration bit length grows at most O_M(|h|+1); the bounding inequality is proved by open notation induction on h using the length recurrence. Use the ordinary PV bounded-recursion-on-notation definition with this explicit polynomial bound; its truncation clause is inactive for all well-formed reachable configurations by the same induction. Thus the displayed defining recurrence on reachable inputs and the absorbing equation have PV proofs. The unary iteration counter is the length of the marked payload, not numeric value; this avoids accidentally simulating exponentially many steps.

At |h|=T there are only finitely many words, and by ground valuation each has a derivation of its halted configuration (or halted flag=1). Finite case analysis using the marker-preserving bit decomposition yields the open assertion for all words of this fixed length. Prove by ordinary open induction on notation that every |h|>=T has halted flag=1: the step from h to appended h·b is either that fixed finite base or inherits the absorbing condition from h. If T=0 the flag is absorbing from initial configuration. For |h|<T, finite ground checks and bit-decomposition case analysis prove equality of g_M with the finite-pop function G_T; for longer inputs both output 0 by the halted-flag theorem. These open Boolean equations are ordinary PV, not a proof of a general halting decision procedure. The needed source rules are Cook's original PV recursion on notation and induction on notation, and the valuation theorem (reference below). All proof size may depend on T, even superpolynomially in M's description. This is enough for existence.

Therefore the decision problem

    given a coded LPV Boolean term with designated safe-word variable h,
    does there exist a ROOT1311-safe term t with an ordinary PV1 proof
    of universal equality to the given term?

is undecidable: a decider would decide whether M halts by applying it to g_M. Provable equality to a safe term IS recursively enumerable, by enumerating safe terms and ordinary PV proof codes. This semidecision is consistent with the undecidability result; one cannot turn it into a total classifier merely by interpreting PV's FP symbols. The non-r.e. semantic result of L1314.1 and r.e.-undecidable provable-equivalence result here are distinct.

A related uniform-cost obstacle: a single evaluator running in one fixed polynomial time in coded LPV definition and ordinary input and evaluating **every** Boolean-output LPV function would imply P=DTIME(n^k) for some fixed k (hold definition fixed), contrary to deterministic time hierarchy. For each fixed source symbol, FP evaluation is guaranteed; there is no exponent uniform over all symbols or proofs. The same caveat applies to any proposed universal PV grounding routine with such a cost guarantee. This is separate from the undecidability result and does not forbid a proof transformer whose output has a term-dependent polynomial resource or whose running time is unbounded computable.

## L1314.3 — Consequence for *global* old-negative proof rewriting

The two reductions above target an exact term-wise normalization that preserves arbitrary-word semantics (or proves universal equality of each original query term to a history-safe one). They show why a complete safe-typing/equivalence solver for all LPV definitions cannot be a general proof normalization method. Ordinary PV's proof of a short or Boolean output does not impose safe-history use. Merely unfolding FP definitions, inspecting occurrence counts, or applying Bellantoni–Cook FP completeness to all arguments as if history were normal cannot solve the causal bound problem.

However the actual desired rewrite of a hypothetical proof of old negation is more specialized. A global rewrite can change query terms, delete logically unnecessary branches, choose different candidate witnesses, and need preserve only the certified winning disjunction. It may ignore reply words on which an earlier Q already fails. It need not preserve arbitrary-word equality to original terms. In particular it may avoid both f_M and g_M even if an inserted irrelevant term has no safe equivalent. The L1305 guard-essentialization theorem shows even semantic minimal support by deletion is insufficient, but still does not exclude such a global rewriting scheme. Also, proving exact equivalence only on the actual special E_d's genuine traces is not the above arbitrary-word problem; these reductions do not establish undecidability of that promised problem.

The positive goal therefore remains a proof-level transformation producing an independently certified winning list in one of the actual defeatable source fragments (ROOT1311, A1306, G1307, Z1310), without preserving every original term. There is no known guarantee for an arbitrary ordinary PV proof, and no result here proves such a proof exists.

## L1314.4 — Syntactic proof production from a genuine normalized counterexample

A useful precise endpoint: suppose a fixed ordinary-PV certified finite Herbrand disjunction H of failed old Q is in a source class for which the external mathematical construction produces a standard e,u,z tuple with every old Q true, and all Skolem equalities respected. For example the ROOT1311 history-safe restricted class has such an external construction.

For each actual query term, substitute the standard numeral tuple into the ordinary PV proof of H. The actual Q characteristic function and each fixed source term are ordinary LPV symbols with intended interpretation. By Cook's valuation theorem (2.18, 2.20), every true closed equation of these terms is provable using their defining equations. In particular, for the actual tuple, each ground Q equals 1 and all requisite consistency equalities have ground proofs. By propositional logic one obtains an ordinary PV proof of contradiction from the instantiated H and these ground equations. This only requires actual finite physical histories and their verified characteristic predicates; there is no need for an ordinary PV proof of the uniform existence or correctness of the external constructed adversary. No assumption of short proof size is made. Indeed it is enough to enumerate standard tuples and evaluate until one sees every Q passes, guaranteed for the restricted source class. The proofs of the ground computations can also be found by proof enumeration or constructed by recursive evaluation of fixed PV definitions.

Thus any genuine global proof rewrite that takes a purported ordinary proof of old negation to an ordinary-PV certified defeatable H yields an *effective syntactic* transformation from that proof to a PV contradiction. This proves relative consistency of PV+D against ordinary PV consistency in the external metatheory, not a proof that PV can certify its own consistency. One can arithmetize a conditional proof-to-contradiction conversion if sufficient meta arithmetic is available, but totality and correctness of a uniform rewrite/internal construction remain separate obligations. The exact target is Con(PV) -> Con(PV+D), or equivalently Prv_PV(not D) -> Prv_PV(bot) under the usual formalized deduction theorem; no standard truth assumption P≠NP is needed for that one-sided relative consistency claim. P≠NP and standard soundness separately exclude proof of D.

If instead one demands a **PV-internal proof of absolute no-proof** of old negation (not merely the relative conversion), then this proves Con(PV) by the elementary ex-falso proof transformation. In ordinary arithmetized PV with the usual derivability conditions, that stronger requirement is Gödel-blocked. Cook's original consistency theorem and Buss–Ignjatovic's bounded consistency results make the warning particularly relevant; no claim all possible bounded consistency predicates are the same in weak arithmetic. There is no such barrier to an external proof of independence or to relative proof conversion verified in a stronger meta-theory. The source normalizer should not be burdened with the stronger, unnecessary internal no-proof assertion.

## Sources and exact scope

- Stephen A. Cook, *Feasibly Constructive Proofs and the Propositional Calculus*, original paper, https://www1.karlin.mff.cuni.cz/~krajicek/cookpv.pdf . Sections 2.7 (notation induction), 2.12 (PV definitions capture FP), 2.16 and following warning (fixed source proof vs variable proof cost), 2.18/2.20 (closed valuation theorem and proof by recursion), 3.10 (ordinary first-order PV1 extension), 4.4 (PV consistency unprovability). The exact citations were inspected in author-hosted PDF.
- S. Buss and A. Ignjatovic, *Unprovability of Consistency Statements in Fragments of Bounded Arithmetic*, https://mathweb.ucsd.edu/~sbuss/ResearchWeb/conBA/paper.pdf . This specifically treats consistency of weak bounded fragments, avoiding an indiscriminate transfer of strong arithmetic cut elimination to PV.
- ROOT1311 (in previous research loop) supplies the actual safe-history suffix locality and the concrete old-record restricted-class exclusion. L1305 supplies the stronger deletion-minimality obstruction on actual delayed failure. No claim either source proves the global normalization.

The new term-equivalence barriers are unconditional, but do not address preservation of only true guarded old responses or target-specific global proof rewrites. A successful proof rewrite must exploit the certified disjunction, not infer safety merely from short output, ordinary PV definability, or maximal effective recognition of semantically equivalent safe programs. No changes to old Q or native record encoding.

## Verification

Pinned Lean 4.26.0 freshly compiled SafeNormalization.lean, three axiom-free support propositions (different output from identical view contradicts locality; all true Q contradict a failed-disjunction; absolute nonproof implies consistency by ex falso). This checks abstract logical implications, not a complete formalization of LPV syntax, undecidability reductions, machine simulation or the valuation theorem. See lean.log.
