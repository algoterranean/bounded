# L2102 — Actual signed-incidence cut-rank DP extends the first-recovery clock theorem beyond assignment width

## 1. Source class with genuinely wide assignments

Retain original literal native D, ordinary unrestricted three-round source W, and the eventual exponential single-valued nondeterministic circuit hardness in E used by L2094/ROOT2087. There is an actual polynomially computable signed-incidence order statistic R(F), defined below on the historical marked CNF raw. For fixed W and constants depending on it, the modified actual degree-d two-hard-sign family admits all first raws with

    R(F1) ≤ floor(sqrt(δ d floor(log₂ d)))

in addition to L2094's original legal width≤floor(δ d floor(log₂ d)) cases and guards/short raws. A universally winning source must escape **both** bounds with probability 1−O(η2+η3) on this actual code distribution. No restriction on later query widths or number of actual prior physical fields. In particular, an ordinary source which generates giant-variable-width first formulas that nevertheless admit the computed low-cut-rank order cannot win in three rounds. This is an algebraic **exact decision and witness retrieval** attack, not a conjecture that arbitrary sources normalize first formulas.

Width can be polynomially larger than d log d independently of this cut-rank. A path CNF with clauses (¬x_i∨x_{i+1}) and an initial unit has R≤1 for the natural variable order at any width. Another actual family consists of n disjoint clauses (x_i∨¬x_{n+i}); the raw natural-order middle cut has rank n, yet component grouping finds rank 1. Both have polynomial raw size (historical unary variable labels). Thus the newly admitted source class is not implied by L2094's assignment-width bound.

## 2. Signed live-clause cut rank

Parse the historical marked raw F using C1201 native_wrapper1130.py and C1505_C1512/A1510/closure2sat.py. Let n be the actual admissible marked assignment width and clauses numbered 0,...,m−1, and use the literal encoding (j,b) for variable j whose value b satisfies that literal. Width n and clause count ≤raw length. Empty clause gives UNSAT immediately; empty conjunction gives the all-zero width assignment. Duplicates and contradictory literal occurrences in one clause are allowed and need no normalization.

For a literal variable permutation O=(j_1,...,j_n), let A_t be the first t variables. Clause index c is live at this cut exactly when its variable list meets both A_t and its complement. Write L_t for live set and M_t for binary matrix, rows (j,b) with j∈A_t, b∈{0,1}, columns c∈L_t, entry 1 iff actual token (j,b) occurs in clause c. All matrix operations below over F₂; duplicate literal occurrences contribute presence, not parity. Let r_t=rank_F₂(M_t), r(O,F)=max_t r_t.

For a prefix assignment a:A_t→{0,1}, define its profile P_t(a)⊂L_t to be the live clauses with at least one satisfied literal in the prefix. Its indicator vector is the Boolean OR of rows (j,a_j), not their XOR. However if U_a is the F₂-linear span of these chosen rows, its **support** (union of nonzero coordinates of vectors in U_a) equals P_t(a) exactly:
- any chosen row belongs to span, so its support lies in support(U_a);
- any linear combination is zero at every coordinate where all chosen rows are zero, so no new support coordinates appear.

Consequently the number of distinct possible profiles at a cut is at most the number of subspaces of the r_t-dimensional full row space. This is a count of arbitrary actual prefix assignments, before restricting to those which already satisfy closed clauses. For 0≤k≤r, the number of k-dimensional subspaces is

    [r choose k]_2 = ∏_{i=0}^{k−1} (2^r−2^i)/(2^k−2^i)
                   ≤ 2^{k(r−k)+k}.

The bound follows by counting ordered independent generators and dividing by the number of ordered bases of each subspace (each denominator factor ≥2^{k−1}). Thus total possible masks

    ≤ (r+1)·2^{floor(r²/4)+r}.

No use of tensor-rank lower bounds, XOR replacement of satisfiability, or approximate Boolean coverage. The exact support identity, finite field rank and subspace count provide an algorithmic state bound.

## 3. Actual marked-witness solver

Compute for each t the live set L_t, clauses C_t closing exactly on assignment of j_t (their last variable in O), and literal occurrence masks B(j,b) across all indexed clauses. Compute all cut ranks by ordinary Gaussian elimination. If threshold fails one may reject eligibility before running exponential dynamic program.

Initialize dictionary {empty mask→empty prefix}. For each next variable j_t and each retained (mask P,prefix a), try b=0,1:
1. Form S=P∪B(j_t,b).
2. Discard if some closing clause in C_t is not in S.
3. Retain state S∩L_t with concrete prefix a followed by b. Merge equal masks, retaining a deterministic representative (e.g. lexicographically least prefix in O's assignment order).

Inductively the dictionary consists exactly of the masks induced by partial assignments satisfying every already closed clause, with one actual witness prefix in each. A clause becoming live or closing at this step has no previous prefix hit unless previously live, so S contains all and only relevant previous/current hits. A clause already closed does not matter and cannot occur in a current literal; a not-yet-started clause cannot be current or previously hit. The closing check is therefore an exact CNF test on all assigned variables. A given future continuation is feasible for two reachable prefixes with the same mask in exactly the same cases: all closed obligations already checked; live future semantics depends on old prefix truth only through that mask; not-yet-started untouched. Thus merging equal masks is complete. At t=n every clause is closed, the only possible mask is empty. Empty final dictionary proves UNSAT; otherwise reassemble retained full assignment in literal numeric order, add original marker, verify with actual Val(F,w), and return the genuine marked witness.

Optionally discard any reachable mask properly contained in another reachable mask at the same cut: any future continuation that completes the smaller mask also completes the larger. Retain actual prefix attached to larger. This does not preserve global lexicographic first witness, so for canonical lex-first either avoid dominance pruning or choose a deterministic order for pruning and use that deterministic (not necessarily lex-first) recovered witness consistently. Existence and exact correct sign preserved. We use the simpler no-dominance solver for clock theorem.

Dictionary keys and prefixes have lengths polynomial in raw size; even a naive pairwise table scan and comparison gives time polynomial(raw length) times 2^{O(r(O,F)²)}, and ordinary deterministic sorted lookup yields the same. Space similarly bounded. No need to enumerate every subspace, infer algebraic factors or guess decompositions. The exact actual mask iteration is the algorithm; the span bounds only control its size. Soundness of original marked witness verified explicitly.

## 4. Polynomial order menu, no hidden decomposition condition

Use a fixed deterministic menu:
- numeric variable order,
- reverse numeric order,
- first literal occurrence order with absent labels appended numerically,
- greedy next variable: among remaining indices choose one minimizing the computed next-cut rank, ties lowest index,
- component-grouping order: compute variable incidence components, merge variables sharing a clause; order components deterministically by least index, and within each component select minimum-max-rank of the preceding four local orders.

Compute candidate order ranks by explicit Gaussian elimination for each cut (greedy computes at most n alternatives at each of n stages). Component grouping completely separates clause obligations; at any cut across concatenated components only current component clauses can be live. Absent labels are singleton components. Empty clauses separately rejected. Each procedure uses polynomial time in actual marked raw length, even when input width huge by first eligibility standards; no expensive treewidth or rankwidth decomposition oracle. Choose a candidate minimizing actual max rank with fixed deterministic tie rule; R(F) denotes this attained bound, not the optimum over all unknown permutations. An application can add any fixed ordinary polynomial-time order generator before defining R and use same proof. No claim this greedy menu obtains all low-rank orders or optimal rankwidth.

The component example in §1 shows an actual exponential profile-dimension reduction in the rank-bound exponent relative to raw natural-order statistic. The DP may also abort at empty dictionary earlier irrespective of structural bound, but such extra easy cases are not needed for the stated eligibility theorem.

## 5. Sharp profile bound in order rank, not a SAT lower bound

There is an explicit rank-r live matrix where the profile cardinality exponent really is quadratic in r. Let prefix variables x_v indexed by all nonzero v∈F₂^r, one final suffix variable z, and one clause C_w for each nonzero w∈F₂^r:

    C_w = z ∨ (∨_{v≠0, v·w=1} x_v).

Encode all these literally in original marked CNF. At cut just before z, all clauses live, positive incidence matrix v·w has rank exactly r (contains coordinate identity), negative rows zero. At all earlier cuts row subsets and live-column restriction cannot increase rank, and after z rank zero. Assign arbitrary subset S of prefix variables true. Its profile is exactly the set of nonzero w not in span(S)^⊥. Every subspace of F₂^r is generated by a subset of nonzero vectors and distinct spans have distinct orthogonal complements, thus distinct OR profiles. No clause closes before z, so all prefixes survive and all these masks occur in the exact undominated-unpruned-state algorithm.

Take a direct decomposition F₂^r=A⊕B with dim A=k=floor(r/2). Graphs of all 2^{k(r−k)} linear maps A→B are distinct k-dimensional subspaces. Therefore profile cardinality ≥2^{floor(r²/4)}. The quadratic exponent of §2's worst-case profile bound is sharp. This does **not** prove a runtime lower bound for general SAT algorithms or dominance-pruned SAT DP: that specific formula is trivially SAT by z=true, and a maximal mask may dominate many others. It bounds the exact full reachable-mask representation; one should not claim an unconditional computational barrier.

Prior-art calibration: Bui-Xuan, Telle, Vatshelle, *Boolean-width of graphs*, Theoretical Computer Science (2011), author manuscript https://www-npa.lip6.fr/~buixuan/files/BTV_boolw.pdf (neighborhood Boolean unions, cut rank and quadratic subspace bound; related tight graph construction). Sæther, Telle, Vatshelle, *Solving MaxSAT and #SAT on structured CNF formulas* (2014), https://arxiv.org/abs/1402.6485 (ps-width, partial-satisfaction set DP on decomposed CNF). The Boolean-union/subspace bound and clause-profile principle are established ideas; this note claims no new generic structural-SAT parameter or generic DP novelty. Its application is the specific signed prefix cut of actual historical CNF, explicit computed order menu, genuine marked witness recovery, and integration with the original conventional-D physical-clock / ordinary KPT source exclusion.

## 6. Plug into L2094 without a new hard phase

Let B_d=d floor(log₂ d), L=floor(δ1 B_d), and let Rcap=floor(sqrt L) (integer square root, polynomial in d length computation; d given unary). Define E if F1 guard/malformed, short ≤floor(sqrt d), legal assignment width≤L, or legal R(F1)≤Rcap. That is deterministic polynomial eligibility, no hidden SAT query. For structural E route, actual first exhaustive search is replaced by §3 exact DP with precomputed chosen order, canonical deterministic witness. Cost ≤2^{K1 L+o(B_d)} after enlarging K1 to absorb r² exponent, matrix computation, all actual fixed-polynomial source/history costs. Width E route and small guard/short cases as L2094. If multiple cases apply choose deterministic route. On short host raw compute direct enumeration regardless of W1; on long first target F1 run chosen exact E route. On other long host raw, use exact real first computation replay and reconstruct the same ordinary canonical marked witness; no call to a SAT oracle. E failure uses arbitrary fixed first sign as before. Select δ1,δ2,δ3 again for enlarged constants satisfying original L2094 dyadic slack with exponential SV hardness. No transfer of old seeds/probability across changed code.

By the existing two-phase ordinary NP-mask proof in L2094, with unchanged literal W2/W3 semantics and actual Q including genuine separate YES witnesses, all E has first correct sign plus actual recoverable passing Q1. The earlier h2 mask B=A∧SAT(F2) and ordinary A=E∧fresh-long-legal-F2 are paid below h2 hardness budget, since new first exact decision/replay cost is bounded. The second true-sign mass ≥Pr(E)/2−3η2. The final existential P_b paid below h3 hardness budget uses actual earlier histories (not hypothetical compressed ones), freely chosen valid second witness when needed, and actual W3 fields. Universal winner forces union mass≤4η3. Hence

    Pr(E) ≤ 6η2+8η3.

Thus any universally winning W must, on nearly all seeds of this new literal code, generate a legal long F1 with width>L and R(F1)>Rcap. This mathematically excludes a concrete larger class than L2094 while retaining actual old degree clock, ordinary source with unrestricted later terms, and the same exponential SV hardness assumption. It does not establish that arbitrary W1 is structurally low-rank or make unconditional PV₁ independence claims. No new stronger bounded theory, no model of full D.

## 7. Verification

Pinned Lean 4.26.0: seven named local lemmas (two axiom-free) check support inclusion under Boolean XOR/selected coefficients, singleton support, exact clause updates/closing, merge invariance and dominance. The full combinatorial counting, DP dictionary induction and native proof-source application are paper-level as above, not Lean formalization of hardness or a new complete native compiler. Python implements ordinary exact marked CNF DP, state merging/witness recovery, polynomial order menu plus optional dominance. 600 randomized formulas, 7,200 order/mode runs, 600 greedy and 604 component-order runs; exhaustive actual Val comparison across 15,571 assignments; 7,226 cut checks, 30,150 transitions, 10,118 merged witnesses, 738 sound dominance drops. Five wide path examples up to width 256, four independent interleaved component examples, 464 exact distinct subspace-support profile counts across r=1,...,5 checked against Gaussian subspace counts. No push/commit.
