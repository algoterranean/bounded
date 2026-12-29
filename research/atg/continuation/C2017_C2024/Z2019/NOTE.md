# Z2019 — Proof-derived canonical ambiguity by bidirectional witness DAGs and direct-sum prime moments

## Main result

Z2011's actual prime-moment witness retrieval needs bounded canonical ambiguity on the source being searched. A1973/A1981's checked relative proof DAGs previously supplied forward witness transport toward protected root keys; a forward proof alone cannot bound or recover canonical source witnesses. Here we isolate the precise additional constructive interface: each admitted proof edge has a **total section on genuine target witnesses** back to its source key. Actual polynomial partial elimination with exact residual, deterministic extension gates and local guarded-choice rules furnish such edges.

For a finite explicitly checked bidirectional witness DAG, arbitrary exponentially many proof paths and original private completions collapse to a canonical tagged disjunction of **distinct reachable terminal raw keys**, with exact ambiguity equal to the sum of terminal witness counts, not the number of paths or original assignments. Z2011's prime moments on this canonical source decompose as an exact arithmetic direct sum of leaf tensors, with no cross-leaf contraction. More strongly, positive retrieval can try individual leaves, so only ONE inhabited leaf needs affordable arithmetic recovery on each of infinitely many relevant inputs; it need not be the same leaf index or share a common successful contraction bound with every leaf. This gives a genuine proof-local i.o. positive retrieval criterion toward IO-A-US; no claim arbitrary source proof has sections or suitable terminal roots.

## 1. Exact actual proof graph and the missing section interface

Fix one actual raw F as the start key, an explicit finite ordered list of nodes with actual literal marked raw keys K_i and edges from higher to strictly earlier ordinals. Some designated nodes are terminal leaf keys. A nonterminal node i carries actual fixed ordinary deterministic maps M_ij on its genuine marked witnesses, one for each outgoing child j, with a checked local covering implication

    Val(K_i,w) => OR_{j edge i→j} Val(K_j,M_ij(w)).

Use genuine A1973 local ordinary resolution/ER/EF or other exact checked relative proof receipts of the implication on actual raw words and deterministic map gates; no unproved semantic equivalence. A root witness can follow the first successful actual map, preserving genuine Val at each step, strict ordinal decreases. This is the earlier **forward relative proof DAG** connection.

Add the distinct condition that each edge i→j used for terminal recovery has one actual deterministic section L_ij satisfying

    Val(K_j,z) => Val(K_i,L_ij(z)).

This is a TOTAL lift of every actual target witness, not just one sampled root, not merely an implication if a separate parent guard happens to hold. The section need not recover the same original parent w, or satisfy M_ij(L_ij(z))=z. Two ordinary decision-witness implications suffice. If an intended section is conditional on a guard, incorporate that guard into the literal target key and check the implication on that actual constrained key, or do not use the edge for this theorem. Local forward coverage must then cover the actual admitted children. Merely putting a protected root among retained clauses gives no such reverse lift.

Maps are actual paid explicit circuits or one fixed FP evaluator on all supplied checked metadata; each output is an actual marked witness of a specific node's raw width. For polynomial many nodes and total explicit map/proof data polynomial in unary source size, composing maps along a path remains polynomial because each intermediate witness width is bounded by that node's explicit raw key, and each circuit/evaluation cost is paid. Do not compose arbitrary uncharged polynomial exponents for a nonstandard number of steps.

These conditions hold for concrete actual source operations:

* Full exact residual of A1981 partial Davis–Putnam elimination: forward clause provenance by genuine resolution. Reverse lift eliminated variables in reverse order. For the current original two families of x-positive and x-negative clauses, if some residual literal part is false, its clause demands one polarity of x. Demands in both polarities would falsify the derived actual resolvent, contradicting residual satisfaction (tautological resolvent cannot be falsified). Choose the required value if any, otherwise deterministic zero; continue. Actual bounded elimination width and explicit logged stages ensure polynomial reconstruction, and original raw Val checked. If residual merely contains a protected root plus extra constraints, no general section to original F follows; require exact residual, or separately proved deterministic lift satisfying all extra clauses.
* Actual deterministic extension definitions with fresh gates, and checked inverse restriction; all added gates paid and uniquely evaluated from existing witness.
* Actual disjunction/guarded-choice node with selector determining one branch, inactive data fixed without constraints; forward actual selector branch, reverse choose requested branch, insert target witness and deterministically fill private fields. If extra selector-dependent constraints exist, they must be included in the actual branch key or verified by lift proof.

The Python control implements an actual special case: every core clause C is replaced by (C OR z_C) AND (C OR NOT z_C) with a distinct private z_C, plus fresh actual private equality bits linked with a chosen core bit. A1981's actual bounded-order resolution generator/checker recovers EXACT core clauses; reverse chooses each z_C=0 and evaluates equality fields. Distinct private assignments can be exponentially numerous while the core has only two canonical witnesses. Cross-layer edges use actual projection to common exact core and reverse into another private shell (not claim all arbitrary relative proofs are two-way).

## 2. Canonical quotient by reachable literal terminal keys

Compute graph reachability and collect distinct terminal literal raw words reachable from start. Let these be G_0,...,G_{l−1}, deduplicated by EXACT raw key bytes/marker syntax, not semantic equivalence. Store one explicit actual start-to-terminal path per distinct key; standard reachability DP on the explicit DAG obtains these without enumerating all possible paths. Path count may be exponential. Terminal occurrences with identical literal key share the same Val and witness format. If metadata makes a section depend on the occurrence, retain the chosen actual path and its metadata; no need that all occurrences share the same map.

Construct one actual legal raw canonical query H:

- l selector bits s_j, constrained exactly one true (one at-least-one clause and pairwise at-most-one clauses, all paid);
- disjoint dense blocks x_j for the exact old marked payload of each G_j;
- each literal clause C of G_j shifted into its block and guarded as (NOT s_j OR C);
- for each bit in block j, the clause (s_j OR NOT x_{j,b}) forces every inactive bit zero;
- genuine marker/header and necessary variable-width fields, no free hidden selector or inactive fields.

If l=0, actual H is the canonical contradiction in the no-terminal case (a finite checked graph's genuine positive witness would force terminal by descent, so none exists). If l>0, every actual H witness is uniquely (j,z) with real Val(G_j,z). Conversely exactly one actual H witness encodes each such pair, because selector and inactive fields are forced, and no optional padding is unconstrained. Thus

    #Val(H) = sum_{distinct reachable literal G_j} #Val(G_j).

This exact canonical ambiguity identity is independent of number of proof paths and number of source/private witnesses. If every terminal is an actual unique witness relation (or UNSAT), then #Val(H)<=l. If each terminal has at most S witnesses, #Val(H)<=l S. If leaf keys carry deterministic gate extensions of unique OWP preimages, the unique claim concerns the full actual marked payload, not only a projected input: each other gate bit is forced, holes handled canonically.

Forward F→H: from actual F witness follow a verified local cover path to some genuine terminal witness, then encode tag and zero inactive blocks. Reverse H→F: parse genuine tag and terminal marked payload, follow stored path for that EXACT key backward using total actual sections; at every step real Val, finally verify actual raw F. No path witness selection ambiguity affects soundness. This is an ordinary FP witness-preserving proof source normalizer when graph and proof data fixed ordinarily FP generated. It is not a bijection with original F witnesses; deliberate many-to-one collapse of private completions and repeated paths.

## 3. Direct-sum prime-moment tensor, with actual coordinate framing

Use Z2011's ring D_p = (GF2[X]/(X^p−1))[epsilon_0,...,epsilon_{M−1}]/(epsilon_i epsilon_j), where M is exact payload width of H. Let offset o_j be the first bit of block j, selector bits occupy indices 0,...,l−1. The numerical index of the canonical H witness encoded from terminal payload z is

    idx_H(j,z) = 2^j + 2^(o_j) idx_Gj(z).

Inactive blocks contribute no index or bit moments. Compute each actual terminal factor tensor with weights for its bit b at GLOBAL index o_j+b:

    X^(2^(o_j+b) value mod p) (1+epsilon_(o_j+b) value).

Multiply contracted terminal tensor by selector weight X^(2^j mod p)(1+epsilon_j). Sum these terms over j in D_p. This is EXACTLY the square-zero cyclic prime moment contraction of H, coefficient by coefficient, because the canonical tagged witnesses are disjoint and sum-of-leaf counts holds. Inactive bits have weight 1, no moment. No need to build one huge factor elimination graph of all selectors/guarded leaf blocks or enumerate paths. Genuine arithmetic sum is over distinct reachable keys, not proof path multiplicities; counting repeated terminal occurrences would potentially cancel in characteristic two, so literal dedup is important. All offsets and actual literal scopes are paid, and actual final H Val is checked. Use Z2011 prime isolation with cap lS to recover a genuine H witness, then stored sections to original F.

This direct-sum arithmetic computation remains polynomial overhead in actual leaf roster/size and ring size when each leaf has a paid correct symbolic contraction. Only genuine symbolic characteristic-two identities lift to square-zero cyclic ring as in Z2011 (scalar GF2 idempotence does not in general). No claim arbitrary leaf contraction cheap. When all leaves are unique relations, global ambiguity l may be polynomial even though original assignments or path counts enormous. Factorized arithmetic works directly on proof chart rather than raw graph rank or purely generic sparsification.

## 4. Stronger proof-local positive retrieval: only one inhabited leaf needs easy arithmetic

For actual ordinary FP unary generator F(1^n), suppose one fixed ordinary FP proof-chart generator produces the finite checked bidirectional DAG above (or finder can enumerate short descriptions in fixed A-iterate budget and independently check all actual proof/map data). On infinitely many actual positive n, require only this:

    There exists at least one reachable inhabited literal leaf G_j(n)
    whose canonical witness count is <= A^r(n), and whose actual
    symbolic prime-moment contraction is obtainable by the short
    description / bounded computation of Z2011 within A^r or a
    fixed additional A-iterate, for one fixed external r.

Leaf j may vary arbitrarily with n; no fixed leaf index or simultaneously good arithmetic computations for other leaves. The graph itself is actual explicit polynomial-sized paid data in unary n (or a fixed A-iterate for an enumerated proof chart). We can run Z2011's positive-only prime search SEPARATELY at every reachable distinct leaf with shared budget, testing short candidate tensor programs exactly as there. Whenever some candidate satisfies actual leaf Val, lift along its stored path and verify actual original F. Inaccurate computations or false positives at other leaves cannot spoil algorithm: genuine Val checks reject invalid candidates, and a verified witness at any admitted leaf is sufficient by a total section. If chosen graph is only candidate-generated, actual checks of map/coverage proofs and final original Val ensure soundness; a correct chart is needed only on successful covered lengths for completeness. Arithmetic work at every leaf capped, so number of leaves/scripts/primes and path replay overhead absorb into fixed A-iterate, since ROOT2007's A is closed under finite polynomial overhead by increasing iteration count. This is ONE fixed ordinary finder in IO-A-time, not a sequence of nonuniform algorithms. The actual i.o. successful lengths satisfy graph paid coverage and one leaf arithmetic condition simultaneously; no unjustified intersection of unrelated infinite sets.

This improves the hypothesis from "the whole canonical disjunction has jointly correct affordable tensor evaluation" to "one inhabited terminal proof key has affordable arithmetic". If terminal keys have at most one canonical witness by actual deterministic inverse verifier, a single prime already suffices per leaf. More generally if a separate IO-A-style premise were only available for unary few-witness formula generators, the explicit canonical H construction turns any such polynomial-leaf, polynomial-leaf-ambiguity **FP-generated** chart family into that subclass; ordinary witness lift supplies original retrieval. No assumption arbitrary unary generator has this chart. This is a proof-local sufficient route toward ROOT2007's positive-only model premise, not a new global theorem from P≠NP or OWF.

## 5. Sharp forward-only obstruction and research scope

A short forward relative proof to a unique target DOES NOT bound the ambiguity in a way that gives a section. Given arbitrary actual H(x), form F(x,u)=H(x) AND (u=1). Map any genuine F witness to the trivial unique target G=(u=1); this map and its ordinary literal proof are immediate, regardless of H. If H is UNSAT, F is UNSAT but G has a unique genuine witness, so no total section exists. If H is SAT, a uniform ordinary FP procedure generating a valid F witness from just the target's known witness and the forward proof for every such F would solve arbitrary SAT: run it and test actual F Val, accepting exactly satisfiable H. Thus under P≠NP no such generic reverse-section synthesis algorithm exists, even if the promised section is needed only in the satisfiable-parent case. This is a rigorous limitation on importing A1973 one-way negative proof DAGs into positive arithmetic recovery. A proof may reach a protected omitted root which is satisfiable ambiently, or may have one-way projection but no efficient/valid inverse; neither alone yields canonical ambiguity for original positives. Our section interface is a genuine additional constructive requirement, not a consequence of uniqueness of the leaf or a choice of representative path.

No current proof that arbitrary ordinary winning W, proof-bearing normalized W, or all ordinary FP unary generators admit paid two-way proof charts of low leaf ambiguity, nor that at least one required inhabited leaf has the arithmetic program bound from standard credible assumptions. This result identifies a concrete source-specific route and a sharp logical obstruction to silently using forward proofs as invertible charts. Negative certificate proof-size and original literal D remain separate layers; no new global independence theorem inferred.

## Verification

Python actual marked raw parser/Val, actual triangular XOR permutation target clauses with unique full deterministic gate witnesses, actual selector disjunction with inactive fields forced zero, A1981 genuine resolution derivation generator/checker for exact private shells, source/target marked sections, shared path DP, direct-sum cyclic moment contraction and actual canonical witness recovery. Three genuine DAG families of 3,6,10 layers (two distinct shell keys each, four leaf occurrences including a repeated literal key and a contradictory leaf); their actual exponentially growing shared-path counts collapse to three distinct literal leaves and two canonical union witnesses each. All residue/bit coefficients checked against independently enumerated terminal witnesses in actual union grammar. Local retrieval from one inhabited leaf tested without recovering other leaves. Forged shell missing an actual guarded clause fails exact residual equality. Genuine forward-only contradictory parent with true singleton leaf demonstrates no total section. Controls implement concrete syntactically verified shell/choice rules, not an arbitrary EF local-cover checker or full ordinary PV proof-extraction machinery.

Fresh totals: 50 graph nodes,88 edges,4774 checked A1981 ordinary proof nodes,2192 paths,9 canonical leaf instances and3 duplicate occurrences over the three graph fixtures,73 genuine forward projections,82 section lifts,6 canonical witnesses,765 residue/bit coefficient checks,480 actual leaf tensor contractions,3 direct-sum prime recoveries,3 one-leaf positive recoveries,6 old private-field variation demonstrations,3 forged shells rejected,1 forward-only obstruction. Six Lean support lemmas all axiom-free, no sorryAx. No commit/push.
