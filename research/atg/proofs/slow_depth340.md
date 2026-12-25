# PI-185 · A strict intermediate extension beyond the proper-stage union

Cycle 346. [E316](../results/E/cycle316.md), [Z297](../results/Z/cycle297.md), [L325](../results/L/cycle325.md), [Z35](../results/Z/cycle35.md). This theorem remains in the positive two-sorted formulation. No full V⁰(2), VTC⁰, TV⁰ or PV₁ nonproof follows. Its new ingredient is a controlled growing-depth version of the simultaneous connectivity restriction argument.

## 1. A slowly growing ordinary-depth PMM lower bound

Write all logs with a fixed base; use natural logs for estimates. Let PMM(W,k) be E316's full layered permutation promise. Take k=floor(log W/2) (or k=Θ((log W)^2)). Fix polynomial size exponent C and constant α<1. Consider circuits with ordinary unbounded AND/OR/unary NOT and arbitrary extra Boolean gates of fan-in at most exp(O((log W)^α)), now with depth D(W)=o(log log log W), rather than fixed constant. Then these circuits do not compute fixed-endpoint PMM at all sufficiently large W (nor on an unbounded sequence of W with the stated size/fan-in/depth bounds). The recurrence also bounds other k≤(log W)^2 conditionally on final query height being <k.

Proof. Replicate fixed-endpoint circuits for all endpoint pairs, as in E316b. Absorb W² into a fixed size exponent C'. Write U=log W; N_i is the residual width at restriction stage i, u_i=log N_i, a_i=U/u_i, and r_i is the vertex query-height bound, starting N_0=W, r_0=1, a_0=1. Take

  ell_i=floor(N_i^(1/(4(r_i+1)))),
  s_i=ceil(8(C'+2)U/u_i),
  r_(i+1)=4 r_i² s_i,    N_(i+1)=ell_i.

These are actual integer parameters at each W. Whenever u_i/(4(r_i+1))→∞ the floor changes logarithm only by a negligible additive term and u_(i+1)≥u_i/(8(r_i+1)). Hence a_(i+1)≤8(r_i+1)a_i. Also r_(i+1)≤C_0(r_i+2)²(a_i+2), for fixed C_0 depending only on C'. Let H_i=max{2, log(r_i+2), log(a_i+2)}. The displayed inequalities imply H_(i+1)≤3H_i+O_C'(1), and thus H_i≤C_1·4^i for a fixed C_1.

This gives a uniform bootstrap for all i≤D(W): 4^D=exp(o(log log U))=(log U)^{o(1)}, so H_i=o(log U). Therefore

  a_i,r_i,s_i=U^{o(1)},  u_i=U^(1-o(1)),

and u_i/(4(r_i+1))=U^(1-o(1))→∞. Formally these estimates can be checked inductively using the explicit bound C_1·4^D as a uniform outer bound; the required floor condition follows from that bound at each previous stage, so there is no circular asymptotic use. The integer side conditions of the simultaneous switching lemma hold for all these i at sufficiently large W, since k≤U², r_i,s_i=U^{o(1)}, and ell_i=exp(U^(1-o(1))). Earlier query trees do not grow under further restrictions.

For an additional gate with J≤exp(O(U^α)) children, its individual switching failure is at most

  [C_2 J r_i (2k)^{r_i} ell_i^(r_i+1)/N_i]^{s_i}.

As ell_i^(r_i+1)≤N_i^(1/4), log J=O(U^α)=o(u_i), and log r_i+r_i log(2k)=U^{o(1)}=o(u_i), this is at most N_i^(−s_i/2) for all large W, uniformly through D(W) levels. For OR or AND use the corresponding union/complement DNF with J=1, and NOT simply complements. By chosen s_i, union over all at most W^{C'} actual gates yields failure probability less than 1. Select a successful common restriction at each stage. This sequential deterministic choice does not need a union bound across alternative histories, and the numerical margins are uniform in stage i. At final level r_D=U^{o(1)}. **To conclude the adversary contradiction we need k≫r_D.** For the use below we take k growing much faster than U^{o(1)}, e.g. k=floor(log W/2) or k=Θ((log W)^2). For arbitrary k→∞ much more slowly the preceding assertion would not follow from D=o(log log log W); in that case a sharper sufficient condition is exp(C_1·4^D)=o(k), with the other conditions as above. We state the final lower-bound conclusion for k=floor(log W/2) (or Θ(log²W)); the more general recurrence is a conditional statement when r_D<k. The residual width still exceeds two and the E316 terminal adversary chooses a live pair, one wholly unqueried layer, and swaps two images. Contradiction.

The same proof works at a sufficiently small positive constant times log log log W with constants fixed, but little-o is convenient for class closure. We make no claim for larger depth regimes or arbitrary changing α approaching 1.

## 2. A named class and a new theory

Define **SlowDepth** to consist of padded nonuniform polynomial-output functions (number arguments measured in unary) with polynomial-size circuits of depth o(log log log(u+C_0)), ordinary E316 gates and arbitrary-gate fan-in exp(O((log(u+2))^α)), for some fixed α<1 per function family. The padding convention is the same as E316d: a single coherent budget implementation handles all arguments of length/value at most u, with explicit encoded lengths and output padding. All finitely many small budgets use fixed constants. The little-o depth condition is stable under any fixed number of compositions, polynomial budget increases, and polynomially many copies in parallel. A finite union of the gate scales takes the maximum α. The polynomial size exponent can increase by a fixed amount under each such operation.

Expand the standard two-sorted structure by names for SlowDepth functions and true universal closures of quantifier-free formulas in the expanded language. Because this class is closed under polynomially many separate copies of a fixed padded function at a polynomial budget, not just finite composition, bounded-number formulas in the expanded language have named truth and least-witness tests: for each bounded quantifier enumerate all unary-bounded values with the corresponding named subtests, combine by unbounded OR/AND, and, if requested, select the least passing bounded index by ordinary bounded comparisons and conjunctions. A fixed formula has a fixed number of nested calls/quantifiers, all domains remain polynomial in the ambient budget, total size stays polynomial, depth adds at most fixed many layers and finitely many o(log log log u) contributions. Comprehension arrays are obtained by parallel copies of a fixed truth test over a polynomially bounded index range. Consequently the generated term hull in an elementary extension satisfies old V⁰, indeed expanded bounded comprehension/induction when stated with the padded function declarations and ordinary bounded formulas. The usual proof of induction in the hull can use the named least counterexample within a bounded interval. This is not a claim about quantification over arbitrary strings, unbounded quantifiers, or uniform algorithms for all SlowDepth names.

The class contains the proper fixed B_α prefix grant functions for every rational α<1 (choose a fixed stretched-log exponent α or a slightly larger one after polynomial budget changes), and all old-language pure bounded truth/least-selection functions. It may not contain every possible n^{o(1)} fan-in scale, but the proper B_α stages suffice for the promised application. The whole finite-proof union is included.

Suppose bare positive L⁺ were provable in this theory. E316's finite-cover/term-hull argument applies because the L⁺ supplied positive full-trace matrix is pure bounded and actual finite lists of named terms compose at padded polynomial budget. Select the first checked valid witness by ordinary bounded verification. Use the exact unchanged L22 short-trie/long-PMM family with W width and k=floor(log W/2), or the longer PI-184 chain ≤Θ(log² W). Serializer and endpoint projection are ordinary bounded-depth polynomial-size circuits; candidate witness has SlowDepth. Under m=poly(W), depth remains o(log log log W), fan-in exp(O((log W)^α)) for fixed α<1. This contradicts §1. Thus L⁺ is unprovable. Standard truth of L₂ (P≠NP sufficient) gives conditional independence.

## 3. Strictly beyond the union of the proper B_α stages (old-language theorem)

We now exhibit a true old-language computation principle in SlowDepth that the proper-stage union does NOT prove. This makes the extension substantive even without the expanded vocabulary.

Let h(v) denote ordinary bit length under the prior pure bounded-number Z35 graph. Fix an eventual unbounded function

  g(W)=max(1,h(h(h(h(W+2)+2)+2)+2))

with harmless finite small-value conventions. Standard g(W)=O(log log log log(W+C_0)+1), and log g(W)=o(log log log W). Use the pure bounded-number graph built by the fixed four successive h computations (bounded witnesses all ≤a fixed polynomial in W+2). The axiom J_g says: for every valid positive W,k with 1≤k≤g(W) and k full permutation matrices (marked encoding, unary width and layer count, entries supplied as binary string), there exists the complete prefix product array Y, containing each W×W matrix of the partial products from layer 0 identity through layer k. Its pure bounded-number verification matrix checks one-hot input matchings, initial identity, and the Boolean matrix recurrence

   Y_{t+1}(i,j) ↔ ∃a<W [Y_t(i,a) ∧ X_{t+1}(a,j)]

at all t<k, i,j<W, with a fixed polynomial canonical marker/size bound and zero/default conventions for invalid encodings. This determines all designated output bits uniquely in the standard model, including PMM(W,k)(1,1).

The array J_g is a standard-true SlowDepth named function: for each of the k+1 prefix products independently compute the product by a balanced binary multiplication tree. Each Boolean matrix multiplication of two W×W matrices uses constant-depth unbounded AND/OR (an OR over W two-input ANDs) and polynomially many gates, with no special gate required. Products over at most k factors have depth O(log(k+1)); all k prefix products and their packed outputs together have polynomial size in the combined budget. Uniform-in-width/layer padded cases can be hardwired and multiplexed in polynomially many parallel length choices; because the domain is unary numerical size, a given padded budget bounds all W,k. The standard cap k≤g(W) implies depth O(log g(W))=o(log log log u) for unbounded budget u (bounded cases hardwire), and default invalid inputs by pure checks. Thus the SlowDepth hull realizes J_g via its pure defining matrix. This establishes unprovability of L⁺ in V⁰ plus all proper B_α and J_g, unconditionally.

Conversely, J_g is not provable in the union of proper B_α:
if it were, finite-term extraction in the fixed-depth subpower-gate hull of E316 gives a polynomial-size fixed-depth candidate-array circuit on all standard valid inputs under the guard. Its pure bounded recurrence can be checked and the first passing candidate selected. The standard complete prefix array is unique on designated coordinates, so projection of the last (1,1) bit yields actual PMM. Hardwire W and k=g(W) or any integer k≤g(W) growing unboundedly with W; g(W)≤log W for large W. E316b excludes this circuit on the full matching promise regardless of how slowly k grows, since its fixed-depth final query height is constant. The contradiction proves that J_g is not derivable from the proper-stage union. J_g is a genuine old-language computation axiomatic strengthening, not just a new name. Therefore

  ⋃_{rational α<1}(V⁰+B_α) ⊊ [⋃_{rational α<1}(V⁰+B_α)]+J_g

and bare L⁺ remains unprovable in the displayed strictly stronger theory. Standard truth of L₂ provides conditional two-sided independence. J_g is a theorem of TV⁰ via monotone circuit valuation, or full polynomial-time trace/computation existence, so the displayed old-language extension lies within TV⁰. **No strictness of the upper inclusion into TV⁰ is shown**, since L⁺ nonprovability at TV⁰ is still open. It also does not assert that J_g implies any full parity or threshold array axiom, or that these theories are comparable beyond the proved inclusions. This is an actual strict refinement beyond the earlier proper-stage union, using an extremely slowly growing depth of parallel matrix-product arrays rather than another fixed interpreter prefix scale.

The expanded SlowDepth model argument is an external proof, not a Lean formalization of circuit restrictions.
