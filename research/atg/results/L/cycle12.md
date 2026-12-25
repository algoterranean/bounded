# L12 · Coherent views of hidden witnesses

**Claim record, revision 1.** L, proposed for independent X and Z review. Dependencies [L8](cycle8.md), [L3a](logic.md) and [L3b](delta.md) for the target consequence. The theorem concerns external logical choices only. The separation example introduces a lower oracle, without changing v1 or asserting an unrelativized complexity separation.

## L12a · A sufficient expansion test and an exact case

Use L8's nonempty standard class K, its shared universal theory with bounded induction T(K), and all fixed polynomially clocked oracle computation symbols. Fix any lower open test C(x,w) including a polynomial bit bound on w and total for every standard member of K. Write K_C for all extensions by a legal choice g for C. For each lower member k let H(k) be a nonempty collection of permitted visible functions h with a fixed polynomial output bound, possibly with joint constraints across queries. Write K_H for the visible extensions.

Suppose one fixed polynomial oracle computation P maps every (k,g) in K_C to a whole legal visible function Pᵏ˒ᵍ ∈ H(k). Then

    Mod(T(K) + Tot(C)) ⊆ lower reducts of Mod(T(K_H)) ⊆ Mod(T(K)),

where Tot(C) is ∀x ∃w C(x,w). If a fixed polynomial oracle computation D satisfies

    ∀k ∈ K ∀h ∈ H(k) ∀x   Cᵏ(x,Dᵏ˒ʰ(x)),

the first inclusion is equality. D may recover a different legal witness. Neither a direct lower test of visible legality nor an inverse of P is required. Negation requires a lower model of the stated totality with no same-domain visible expansion, a bad reduct, or, under the additional D hypothesis, a visible model whose reduct omits totality.

**Proof.** L8 gives a same-domain g expansion. Interpret h by P and every new computation by inlining P, clipping its answers to the prescribed polynomial bound on arbitrary histories and keeping fixed clocks. Each translated symbol is a named lower-plus-g computation. An open axiom true for all visible choices translates to a shared open universal axiom for K_C, since every standard image is legal. Fixed substitution keeps every bounded induction instance bounded. This gives the first inclusion even if some visible standard choices are unreachable by P. The second follows by restriction. When D exists, its displayed correctness law is itself a shared open universal axiom with the named computation D. Existential introduction proves totality in every reduct. The same reasoning works if T(K_H) proves totality by some other internal argument.

In particular a possibly non-open relation ∃v C(x,u,v) can expose just u, taking g to select the whole pair. A more general interface can expose only individual coordinates of a jointly chosen witness. If lower totality is already provable, the first inclusion alone gives conservativity for **all** lower sentences. Fixed towers iterate. For L₂ it suffices that totality hold at each step in all lower countermodels. Over an L8 tower starting with a finite family of true total open base searches this preserves the at-most-one base call criterion, with zero calls for an empty base. This is conditional on the stated totalities, and supplies no reason to remove an arbitrary base call. Standard separation remains the separate negative-proof condition.

## L12b · No direct scanner, and a strict loss on projection

Let K consist of all bit oracles A marking exactly two distinct n-bit words at each length n≥2. Use x=1ⁿ for these lengths and let C(x,w) require |w|=n and A(w)=1. All other x require w=ε. For a legal choice g expose h(1ⁿ,i) = bit i of g(1ⁿ) on 1≤i≤n, with a default zero elsewhere. All bits for a given n refer to **one** chosen mark. Allow every such view. P reads that bit. D concatenates the n indexed replies. Thus the exact reduct criterion applies. With a single marked word per length the same example gives a unique visible choice.

There is no polynomial lower oracle test, uniform over K, even for whether the single record h(1ⁿ,1)=0 extends to a legal view. On a large n fix the other lengths legally and answer all length-n probes by zero. There are more unprobed words in either half than the two marks needed. Placing both marks in the zero half allows the record, and placing both in the one half forbids it, with the identical execution. This excludes an exact lower test of table extendibility already at one entry. It does not exclude tests using other visible answers.

Now expose **just the first bit**, denoted b(1ⁿ), with the same default and all legal choices. Write K_b for this class. Then

    ∃M ⊨ T(K_b)   M ⊨ ¬Tot(C).

Thus the first inclusion in L12a can be strict. Even after adding every shared universal truth and bounded induction with computation symbols, the visible oracle need not force its hidden witness. A falsifier would be a proof of Tot(C) in T(K_b).

**Proof by compactness and a length cut.** In a standard structure J_N let A have no marks at length N≥2, and exactly two at every other required length. Let b be legal elsewhere and b(1ᴺ)=0. Interpret all machines by their actual clocked computations. Name a=1ᴺ. For each fixed shared universal sentence ∀z φ(z) of K_b and each fixed d≥1, eventually J_N satisfies

    ∀z [each |zᵢ| ≤ (|a|+2)^d → φ(z)].

Otherwise fix a false tuple. Evaluation makes polynomially many queries in N, including all terms and nested machine calls. Add two unqueried length-N marks starting with zero. Keeping b unchanged now gives a legal standard member of K_b. Every logged answer is unchanged, so the same tuple contradicts shared truth. The repair may depend on the tuple, since it is used only to contradict that particular failure.

Take the eventual first-order theory of the J_N with a named. Every finite subset holds in a common J_N, so [Scanlon, Theorem 16.1, p. 79](https://math.berkeley.edu/~scanlon/225af13lectures/ModelTheoryNotes.pdf#page=79) gives a model. In it a is unary of nonstandard length with no mark of that length. Retain all words of lengths ≤ (|a|+2)^d for some standard d. Every symbol has a fixed polynomial output bound in every J_N, hence the cut is closed. Every bounded quantifier retains its entire range at cut parameters, including dependent bounds. All displayed restricted assertions therefore give the shared universal axioms on the cut. The universally closed endpoint form of each bounded induction instance, with step restricted below the endpoint, holds in every J_N because these have standard integers, independent of oracle legality. It descends by bounded absoluteness. Thus the cut models T(K_b) and a still witnesses missing totality.

**Quantitative boundary for this example.** If a prefix view exposes n−s(n) bits of one chosen mark at length n, with 0≤s(n)≤n computable in polynomial time on unary input, the same cut proof works whenever 2^s(n) exceeds every polynomial on a common subsequence. Use that subsequence of J_N and place both marks in the retained all-zero prefix cylinder. When 2^s(n) is polynomially bounded, a deterministic lower-plus-view computation can check all suffixes and return a marked completion. Its correctness law gives the exact criterion. Failure of a polynomial bound yields the required common subsequence by choosing increasing Nⱼ with 2^s(Nⱼ) > (Nⱼ+2)^j. This threshold concerns the projected oracle example only.

## Costs, scope and review

The bit view uses n queries of length O(n+log(n+2)) to recover a full word. A prefix with polynomially many completions costs O((n+1)² 2^s(n)) ordinary work with bit-oracle access. The compactness argument evaluates one fixed formula at one bounded tuple at a time. It gives no uniform exponent across formulas. The v1 table keeps q states, m=q+1+36q(⌈log₂(q+2)⌉+12) bits and its inclusive (|F|+2)² deadline. No native advice, ports or aggregate recovery estimate are added. For baseline control use the command in [L3c](cycle5.md). No finite check validates the cut.

Review standard image legality, substitution of all named computations, the two possible completions of one record, tuple-dependent repairs and endpoint induction on the cut. Next test whether recovering a hidden witness can be replaced by a weaker internal proof of totality for an explicit view whose legal outputs do not themselves encode a full witness. No inference to NoRef₂ or a separation between PB and Sel is made.
