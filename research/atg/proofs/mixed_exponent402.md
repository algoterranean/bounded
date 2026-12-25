# PI-193 · Full-exponent P≠NP independence with a short supplied prefix and a negative suffix

Cycle 402. Dependencies [PI-191](full_exponent394.md), [L22](../results/L/cycle22.md), [E316](../results/E/cycle316.md), [E349](../results/E/cycle349.md), [E365](../results/E/cycle365.md), [L364](../results/L/cycle364.md), [PI-188](two_parameter370.md). This gives a strictly weaker *trace-supply demand* than bare positive full execution, retaining a genuine universally negative statement after a short supplied prefix. It does not assert the bare negative formulation omitting every trace or independence at TV⁰/PV₁. General comparison of strengths of the full sentences over V⁰ beyond the implications proved below is not claimed.

## 1. A natural all-exponent mixed sentence

Use the same exact raw input, positive marked pair Y, formula width n=n(Y), Good(Y) verifying the actual assignment, and inclusive native trace convention of L22. For a pure bounded-number total graph g of a nondecreasing function, set u(n)=n+g(n), with u(n)≤(n+2)^2. Concretely take

    g(n)=h(h(n+2)),

where h is the ordinary bit-length graph of Z35. This is an unbounded doubly logarithmic extra prefix budget; the finitely small values satisfy u(n)≤Q(n) and can be checked directly by the fixed bit-length bounds. The fixed composition has a pure bounded graph total in V⁰. For all-exponent robustness use PowCert(n+2,d,t,W) from PI191 as a **supplied guard**, not an unconditional demand to produce arbitrary unary powers. Define

    Φ_mix := ∀E ∀d≥1 ∃Y,P
      [ Good(Y) ∧ Trace(E,Y,P,u(n))
        ∧ ∀t,W,Z (
            PowCert(n+2,d,t,W) ∧ Trace(E,Y,Z,t)
            → ¬Succ_t(E,Y,Z,t)) ].

Here Succ_t is actual verifying acceptance by time t, not the special Q predicate applied to a longer execution. The mixed formula demands a genuine short prefix, followed by a universal no-success assertion for the appropriate polynomial clock. Even for d=1, the prefix is an independent supplied execution through its own specified u; it need not be within the requested clock t. It is computable as a finite standard trace and does not alter which times count as success. We are not adding a demand for the existence of any unbounded exponent time or full certified trace.

The standard model satisfies Φ_mix iff P≠NP, exactly as in PI191: under P≠NP each fixed valid native machine and standard polynomial exponent has some positive failure, every standard prefix is available and the unique deterministic run at the proper clock cannot succeed; invalid programs use the rejecting convention. Conversely P=NP yields a native polynomial-clock search machine succeeding on all positive raw inputs for some d, by witness self-reduction and fixed polynomial-overhead compilation. Every standard legitimate power chain and accepting trace can then be supplied to refute the universal negative part, for every positive Y. This is equivalence of a natural full all-polynomial-exponents search lower bound, not just fixed L₂.

Inside V⁰ the d=2 instance recovers L^g of L22: from the given Y compute Q(n)=(n+2)^2 and construct the three-row one-hot multiplication chain by pure bounded comprehension, then apply the negative suffix to any supplied full Q-trace. Keep the supplied prefix P. Therefore

    V⁰ ⊢ Φ_mix → L^g.

There is no general inference L^g→L⁺ without actual full trace existence; we instead extend the nonproof of the mixed formula itself.

## 2. Hard family with a doubly-logarithmic extra prefix

Let W grow through powers of two, q=W², h₀=floor(log₂ q/4), and use exactly the L22/E316 native short trie and product arm, including true input/work origins, all 36 rows and original inclusive clock. For clarity h₀ is the cutoff and h(·) the bit-length function. Set

    k(W) = max(1, floor(g(h₀)/2))

at large W, treating finitely small cases as immaterial. Standard k(W)=Θ(log log log W)=Θ(L₃(W)): h₀=Θ(log W) and g(h₀) is doubly logarithmic in h₀. The table size and actual trie costs remain polynomial in W (specifically o(q) active states for trie/product). Every short positive n≤h₀ has a literal genuine successful execution installed as before. For every n>h₀ the chain exposes its actual endpoint by step h₀+2+k. Since g is nondecreasing, at all sufficiently large W and n≥h₀+1 we have

    u(n)=n+g(n) ≥ h₀+1+g(h₀) ≥ h₀+2+k.

All full native failure traces are long as before. Crucially the supplied prefix of any LONG candidate already exposes the endpoint; no claim about the existential theorem providing the missing full trace is required. Choice of balanced IDs PI189 optional; any of the fixed layouts with ordinary serializer/projector and short trie works unchanged.

## 3. The actual upper hulls still forbid this shorter product

The E365 admissible-profile hull fixed-depth size exp(O(U L₄^a)), U=ln W, has spectral recurrence H=O(L₅(W)). L364's mixed dedicated parity/otherwise arbitrary count hull has the same size/depth bound and (by treating both types as arbitrary) H=O(L₅(W)). Every actual family has fixed admissible profiles F,G≫L₅, so all E349 numerical margins apart from the final query length were already checked. For the present chain k=Θ(L₃), log k=L₄(W)+O(1), and

    H=O(L₅(W))=o(L₄(W))=o(log k).

Consequently exp(H)<k; also 2≤k≤U². The same simultaneous restrictions exclude exact PMM at this shorter chain. Likewise PI188's grid hulls with fixed product exponent s>1 have H=O(L₅(W)^s); every fixed power of L₅ is o(L₄), and the p/q fan-in margin still follows from s<p<q. The upper parity/count towers and their directed finite-proof unions handled by these hulls therefore admit the required lower bound. All earlier old-language theories below those by the established proper inclusions (L356/E357 etc.) inherit the resulting nonproof. E373's all-input sparse-value effective caps at the same resource scales also preserve it. No claim is made for an unproved critical join outside the known bounds or for arbitrary larger circuit classes.

## 4. Compactness with the actual negative tail

For a fixed old-language theory T realized by the corresponding named hull, work in the standard expansion by the permitted polynomial-output functions with bounded truth and least choice. Include the hard-table relation and numerical width/cutoff as auxiliary parameters (not extra comprehension predicates). If a finite list of terms produced on every such hard table a long Good(Y) and a correct supplied prefix P through u(n), the pure bounded check and first passing selection would produce the product endpoint in the same resource class, including polynomial table serialization and output bounds. This contradicts §3 for arbitrarily large W. Thus for every finite list of terms on the hard parameters there is a standard arbitrarily large such table with all list candidates missing the long-good-valid-prefix condition. By compactness in an elementary extension, pick one table E and genuine cutoff/width parameters simultaneously omitting every such term pair. Take the generated term hull with the usual bounded pure absoluteness from named least-witness functions, realizing T as in E365/L364/PI188.

The negative suffix does not need to be witnessed by an algorithm. Every possible Y,P in this hull is a term pair. If Y is long, the pure checked prefix condition fails by construction. If Y is short and Good, the literal trie has a genuine successful full Q run. The standard function giving its full trace is named in all relevant hulls: at each padded W there are only 2^(h₀+1) polynomially many short raw words; hardwire their exact successful configurations, table-width and input data, and multiplex by word and fixed markers with ordinary polynomial constant-depth circuits. The product permutations never enter these executions; all fixed labels and trie contents are known at that width. Provide harmless default values outside the indicated standard hard input cases. A pure standard universal implication on these hard inputs guarantees the reconstructed successful trace, and in the term hull Good and the bounded trace matrix are absolute. Thus there is an actually supplied successful full rival Z in the hull, contradicting the negative suffix of L^g for that Y. This is the L22 short-trie protection of the mixed formula, not an assumption that every trace exists in the reduct.

All possible hull pairs are excluded, so T ⊬ L^g. Any finite proof in one of the constructed nested/directed unions lies in one stage to which the argument applies (and subtheories inherit the nonproof). The earlier established old-language ladders and admissible PI188 grid families consequently omit Φ_mix by the weak-base implication in §1. Standard truth of P≠NP and soundness then show its negation unprovable, yielding conditional independence for this mixed full P≠NP-equivalent sentence in the same proved hierarchy region. This is a separate nonproof, not a tautological consequence of L⁺ nonproof alone.

## 5. Boundaries: how close to a conventional negative formulation?

The positive witness now supplies only n+O(log log n) actual updates rather than the full (possibly vastly larger) polynomial-clock trace. The remainder is a universal negative success assertion, which is the natural negative predicate of interest. This is formulation robustness in a concrete additional direction and avoids asserting arbitrary-power unary totality. A variational extension works for any pure bounded-number total prefix graph u=n+g(n) with enough g(h₀) to fit k→∞ and log k≫H for the relevant actual named class; e.g. larger fixed positive fractional powers of n are also eligible. Arbitrarily slow extra budgets are not justified by the existing recurrence in the strongest hulls, and dropping the actual supplied prefix entirely loses the product projection. Nor can we automatically eliminate the leading n in the pure sentence: L22's short-success protection and native timing must still be checked for the new predicate, not just projected away.

The bare negative no-accepting-trace formulation can hold in a weak model even when relevant computation traces are missing; an ordinary proof of Φ_minus→Φ_mix would require actual witness information not contained in the negative assertion. Adding full trace existence is not a free remedy (PI32/Z28d identify V⁰+Tr with TV⁰). A genuinely full VM or PV₁ positive/negative theorem is still open; the model considered here has only the specified named resources. We do not claim independence of every standard-equivalent expression or of full standard V⁰(2), VTC⁰, TV⁰ or PV₁. The same original principal fixed-native lower-bound implications remain open.
