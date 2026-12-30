# Z2691 — Literal view-factored KPT/Herbrand sources and polynomial path-factor guard certificates

This pass targets the actual exhaustion guard from Z2675/2683 without assuming EF optimality. New source class: a **fixed-round student whose formed query terms see only a paid polynomial-cardinality view of each previous physical reply**. Its exact uniform literal guard can be decomposed into polynomially many independent per-slot receipt queries. This exposes where a hard proof-sensitive guard must actually arise. We also obtain a direct complete-reply-roster class for literal bounded-width targets. No claim every PV/S₂ proof belongs to the fragment.

## 1. Actual target and canonical anchors

Original Oliveira [5.14 and 5.15](https://arxiv.org/html/2504.04416v1#S5.SS2.SSS2), actual ordinary EF proof verifier and caps |φ|^k or Q(|φ|), not a re-encoded lower-bound statement. Let NC_k(T) denote the Hsieh–Jain–Li–Mathialagan [TR26-098](https://eccc.weizmann.ac.il/report/2026/098/download/) Definition 4.27 / Assumption 2 no T-provably sound NP certification of fixed-k EF hardness accepting infinitely many actual tautologies. This is a named conjectural premise, not inferred from LWE/SXDH or P≠NP.

Restrict the finite signed Herbrand student's input to the explicit canonical anchor a_n=2^(n−1), binary length n. The original universal target forces correctness on these anchors. Under NC_k the complete program has no cofinally reachable full prefix (ordinary PV finite strategy, or Z2675 S₂¹ signed compiler with terminal flags INCLUDED); minimal exhausted j exists and there are infinitely many n with a legal j−1 prefix. Canonical anchors avoid enumerating exponentially many inputs of the same length. For any uniform alternative guard encoding of exact reachability with standard truth equivalence and actual T-provable witness embedding of accepting prefixes, Z2675 proves: the guard is an actual eventual tautology, and every fixed polynomial EF-size bound fails at all sufficiently large predecessor-support lengths. A short guard proof plus actual earlier prefix would certify hardness of the current literal φ≥a_n by appending a supposed short proof. All physical widths polynomial in n≤|φ|.

## 2. Exact restricted source grammar — tag and pinned bit observations only

Use the original historical BinaryPVFormation.Code, Term, and evalTerm (Lean imports actual archived module), not a detached oracle. For each fixed request i restrict its query term and all relevant future continuation state to a syntactic factorization through previous views:

    .app (.compose body) (fun j => viewTerm_j)

where each viewTerm is an actual formed projection from the physical reply and body can be ANY actual formed PV term on the anchor/previous view coordinates, including notation recursion. The checked actual_comp_views theorem proves exact evaluator invariance for this actual term syntax when all view arguments are equal. In ordinary object PV, composition defining equations and substitutivity yield corresponding open equality for these explicit compositions. No theorem claims arbitrary KPT terms admit this factorization.

For this pass choose these observable reply fields:
- signed reply tag (falsifier, short EF proof, normalized dummy);
- for an actual marked falsifier assignment of query's negative-CNF presentation C, at most h(n)≤c log(n+2) actual coordinate bits in a supplied index list P, each index <formulaWidth(C). Positions may be computed from the anchor and preceding observable views before issuing query. Physical assignment length is determined by C (not hidden witness information). Tag and selected coordinates are the whole view;
- for EF PROOF replies, tag only. No inspection of proof length, internal proof bits, proof names or arbitrary full-reply functions. Ineligible/unused slots have fixed dummy tag.

All transition terms must factor, including state used for future requests or terminal behavior; equal views guarantee identical following ordinary literal proposals. Indices can repeat or be empty. Fixed r gives ≤poly(n) syntactic view paths. This is an actual restricted fragment of literal input dependence, not a general information-bound theorem.

For historical marked CNF witness use actual PaperII.encodeCNF, semanticVerify, RawParser.parse/verify and BinaryPVGrammarBits.bitCode. Lean marked_observed_bit proves reading numeric decodeBits (a++[true]) at i<a.length equals actual raw assignment bit, and marked_views_equal proves equality of formed bit output on equal observed positions. Marker is NOT an assignment bit. Literal ordinary target formula is fixed builder φ=NOT of actual raw CNF C, not arbitrary ordinary formulas replaced by p-equivalent ones.

## 3. Exact pinned predicates and polynomial path-factor guard

For each fixed syntactically possible length-j path ρ compute its actual proposals from anchor and observable view values, without finding full satisfying assignment/proof. Receipts along a path are **independent private variables after fixing the observable views**.

For a falsifier tag/selected coordinate pattern β, append actual literal unit clauses:

    pinned(C,P,β)=C ∧ ∧_{(i,b)} (x_i=b).

Because every i belongs to existing formula width, physical assignment width remains the same. Lean pinned_width, semantic_pinned, actual_marked_pinned establish exact native parser/marked verifier equivalence: same actual original marked assignment satisfies native pinned formula iff it satisfied original with exactly those observed bits. Local receipt query is satisfiability of pinned(C); local absence guard is ordinary NOT-pinned(C).

For a proof tag, local receipt query is exact actual ordinary EF proof existence for literal φ at cap |φ|^k. Use actual polynomial-paid Cook verifier CNF C_proof(φ,k); its local absence guard is NOT-Cook of that actual NP predicate. No proof-view restrictions other than tag. Ineligible/dummy has fixed legal reply. Signed S₂ selector queries follow the same pattern for literal NOT-Cook witness predicates IF their observable receipt dependence also factors (full selected W_A witnesses may violate the restriction; no such general theorem). Meta B proof flag remains a legal continuation as Z2675 requires, rather than excluded by a semantic assumption.

Alternate guard: for every syntactic view path ρ introduce selector y_ρ; one clause requires some path selected. Copy every local receipt CNF for that path with independent private variables and gate every clause by ¬y_ρ. Polynomially many paths/slots, every declared receipt domain and variable index physically polynomial. Call C'_n this actual literal CNF and G'_n=¬C'_n with easy ordinary padding |G'_n|≥n.

Exact standard semantics:
- Actual legal original prefix yields its actual view path and same physical receipt witness fields for all local predicates. Choose that selector; witness assignments to gated copies give a concrete falsifier of G'_n.
- A satisfying assignment picks a path whose independent receipts are all legal for its local queries. As terms factor through these views, those receipts compose into one actual legal original prefix, with the same computed queries. No demand to use a single inconsistent full witness across different view paths.

PathFactor2691 checks exact local independent-receipt / no-path empty-row logic. Native pinning and evaluator lemmas check actual bridge pieces. T-provable accepted-prefix→falsifying-assignment embedding for this compiler uses explicit actual object term composition equations, pinning correctness, and ordinary Cook witness verification. We rely on those standard actual source laws as in Z2675, not a freshly serialized object proof of the entire compiler. T need not prove G'_n's eventual truth. This is the limited actual source representation-robust interface of Z2675, not blanket encoding invariance.

## 4. Local proof composition without OPT

If every syntactically possible path in the exhausted guard has at least one impossible local receipt query whose literal absence guard has actual EF proof ≤(n+2)^d, one common fixed d, then G'_n has polynomial EF proof:

- Under common C'_n antecedent and y_ρ assumption, the gated clauses imply the chosen local row clauses; use actual ordinary EF proof of local NOT-C_row, rename its fresh extension variables apart, derive C'_n→¬y_ρ by standard implication/composition.
- Do this for every polynomially many selectors using polynomially many local proof lines. The literal at-least-one-selector clause gives contradiction under C'_n. Output ordinary ¬C'_n including easy padding.

No need for the *whole transcript* checker to have low treewidth; exact view factorization yields separately queried independent receipt predicates. Thus a genuine source-restricted EF upper bound, not merely syntactic clause count of original Cook checker.

**Local hard-path theorem.** Under NC_k(T) and a hypothetical view-factored proof, for each fixed d and every sufficiently large predecessor-support n there is a syntactically possible view path ρ such that EVERY impossible local receipt on it has no actual ordinary EF proof of its literal absence guard within (n+2)^d. At least one impossible row on that path exists because prefix j exhausted. Otherwise polynomial local proof composition gives forbidden polynomial guard proof. Local guards have polynomial physical size in n, may be padded ≥n where appropriate, hence hardness in n implies arbitrarily exterior polynomial lower bounds at such occurrences. The path may be counterfactual (earlier receipts may already be impossible), not necessarily a genuinely reachable execution. If all earlier impossible local queries have short proofs, then a hard last row occurs on an actually reachable predecessor view. Do not infer generic reachability.

## 5. False formula proof-tag versus genuine hard formula

If constrained falsifier queries of the source all have polynomial refutations when unsat, e.g. literal negative-CNFs of logarithmic induced width (adding units cannot increase width), literal affine, nonlinear backdoor or other actual section classes preserved by pinning (Z2683), then a hard path from §4 must include a hard proof-tag absence guard.

If ordinary φ actually FALSE, any actual falsifier w provides polynomial EF proof of literal “no ordinary EF proof of φ≤|φ|^k”. Reason: ordinary PV proves EF soundness, i.e. falsifier(φ,w)→¬Proof(φ,p). Take its standard propositional translation with φ,w fixed actual words and proof variables bounded by the paid k-cap. Evaluate the fixed falsifier check, use exact literal Cook gate-constraint correctness to derive negation of the whole proof-checker CNF. This is the actual ordinary EF soundness translation (Oliveira §5.1.2, Cook), not an efficient method of discovering w nor alternate proof encoding. The standard construction yields a proof-length bound uniform in the actual φ and existing w; full serialized native converter not constructed here.

Thus in the constrained-falsifier-easy fragment a hard local proof-tag row MUST concern an actual genuine tautology φ with no actual |φ|^k proof, and the literal bounded-proof-existence guard itself is large. This identifies a source-specific second-order hardness barrier on a literal real ordinary formula from the finite view tree rather than opaque whole-transcript hardness. It does not contradict NC_k and does not solve the unrestricted problem.

## 6. Complete-view roster subclass / direct proof-source obstruction

Concrete sufficient subclass: literal negative-CNF proposals furnished by actual FP syntax generators with supplied elimination orders of width ≤c log |C| (e.g. disjoint private constant-width blocks with ≤c log |C| shared variable names, or read-once chain of bounded-size literal gate blocks with supplied order). Units pinning selected coordinates preserve the width order. For each falsifier-view pattern actual DP decides satisfiability in polynomial time, reconstructs a same-view witness by reverse pivot extension, or emits actual refutation. For unconstrained C if unsat, DP plus ordinary EF conversion supplies actual proof of original literal negative formula; if C sat, ordinary soundness forbids a proof reply. If exterior k exceeds that fixed proof-size exponent, canonical proof fits whenever proof-tag legal, and every legal falsifier view has an actual representative. For original Q, any fixed polynomial fits at sufficiently large eligible anchors; for fixed small k explicit degree condition necessary. Thus actual polynomial view roster with a genuine reply whenever one exists, not an arbitrary shortest-proof oracle.

If a hypothetical PV KPT winning student is restricted entirely to these actual literal source conditions and adequate cap, the teacher can furnish a valid reply at every stage and hence refute winning guarantee outright. For S₂ original Ψ, if all actual strict selector input CNFs are ALSO in genuine feasible deterministic witness-search classes, evaluate D/W and inspect the paid finite halving prefix chain for a genuine mixed boundary, choose arbitrary legal B, then actual teacher receipts. This is an unconditional obstruction to that **restricted proof-source fragment**, not unrestricted theorem. For less globally solvable sources the local path factor theorem under NC_k above isolates proof-existence guards. Mere polynomial-time proof checking, logspace with repeated inputs, truth ranks or affine counts do not ensure supplied local certificate class or bounded observed replies.

## 7. Verification

ViewSource2691.lean imports actual historical PaperII and BinaryPVGrammarBits objects. Seven clean endpoints: pin width/equivalence, actual marked native verifier, actual formed composition view equality, exact marked numeric coordinate bit/equality. PathFactor2691.lean checks five finite independent-receipt, empty-row, selector contradiction and hard-path logical kernels. Twelve principal printed audits, one axiom-free, remaining standard Lean axioms, no sorryAx. Actual interpreter/metatheoretic kernel, not a new serialized object KPT theorem.

Native controls: 1,516 actual marked Val comparisons,96 pinned views,48 actual positive and48 actual negative roster rows,82 original witnesses verified same-view covered; 1,058 actual ER records for tiny exhaustive pinned queries,85,396 selected converted native EF bits; actual historical 7-bit c=1 cap fixture all128 proof codes rejected. Four two-stage view path controls, empty guard actual ER1,365 bits, converted native EF63,753 bits accepted/truncation rejected. Meta toy uses explicitly tested finite proof-receipt domain simplified to constant false branch, not a general symbolic native Cook proof checker. Selected historical p-equivalent EF verifier used for finite controls only; ordinary literal EF proof-size composition above not a fixed-cap encoding invariance claim.

No push. Neither unrestricted original Oliveira problem solved.
