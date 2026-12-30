# Z2763 — Exact one-bit proof-complexity generator representation of fixed-degree EF immunity

**Scope:** Original Oliveira 5.14, and relation to identifiable proof-complexity/cryptographic assumptions; no BRCP or variants. This cycle gives an exact one-bit generator equivalence for the *Pure* premise used in Z2715, conditional on a base strong generator, plus a precise limitation concerning *Mixed* and S₂¹. It does not pretend existing strong-generator conjecture implies that our constructed generator is strong.

Primary sources: Jan Krajíček, [On the existence of strong proof complexity generators](https://arxiv.org/abs/2208.11642), Conjecture 1.1 (ECCC TR22-120, [journal](https://www.cambridge.org/core/journals/bulletin-of-symbolic-logic/article/on-the-existence-of-strong-proof-complexity-generators/84EA24D938C0775C59BE4D54E5E645B5)); Oliveira [Problems 5.14/5.15](https://arxiv.org/html/2504.04416v1#S5.SS2.SSS2). See also Krajíček [On NP∩coNP proof complexity generators](https://arxiv.org/html/2506.20221v2), LMCS 2026, §§2–4, discussed in §5 below.

## 1. Definitions and a useful closure of strong generators

For a uniform polynomial-time one-bit stretching map g:{0,1}*→{0,1}*, call g **strong** if complement of its range has no infinite NP subset; this is the exact ordinary complexity statement in Krajíček Conjecture 1.1. In this note assume a single such base g exists. No derivation from ordinary OWF or NP≠coNP asserted.

**Iteration lemma.** The composition g² (two-bit stretching map) also has no infinite NP subset of its range complement.

Proof: let L∈NP be disjoint from range(g²). P={x:g(x)∈L} lies in NP by uniform FP preimage. It is disjoint from range(g), hence finite by strength. Since g(P)=range(g)∩L is finite, if L were infinite then L\g(P) would be infinite NP and disjoint from range(g), contradiction. This works for arbitrary finite iterations, using NP closure under FP preimages and finite exceptions. It does not require g injective, surjective on any subspace, or efficient inversion. This elementary closure is checked in Lean (`iterate_twice`); it is not claimed novel.

Fix ordinary **actual** EF encoding/checker and physical exterior k≥1. Define
    Hard_k = {f : valid formula, tautology, no EF proof of f of physical length ≤ |f|^k }.
    Easy_k = complement of Hard_k on all binary formula codes.

Easy_k is NP: malformed formula, or actual falsifying assignment, or actual capped EF proof. Let d be a fixed integer large enough for physical standard falsifier field width (polynomial in formula length for the chosen ordinary grammar), and let ℓ≥max(k,d,1) absorb fixed coefficients. No p-equivalent re-encoding changes the exterior EF cap k.

## 2. Explicit actual one-bit generator with sparse canonical reservation

We construct an ordinary uniform FP G_k from g and the actual Easy_k checks. For each input formula code f of m bits select

    w(m)=(m+2)^ℓ,   N(m)=4(m+2)^(ℓ+2),
    e(f)=1 || f || 1 || 0^(N(m)−m−1).

Thus e(f) has N(m)+1 bits. These are raw bitstrings; N(m) strictly increasing, its inverse m at specified length computed by ordinary loop/search polynomial in physical input length. "Canonical" means exactly some e(f), **including malformed formula strings**. Canonicality and decoder are uniform FP: recover length m from N, inspect prefix and zero suffix, recover f. The output map e is injective and polynomial-time, with polynomial output length. At any length all-zero word is noncanonical (fallback). At lengths not matching N(m)+1 there are no canonical words.

Take physical seed s of N bits, N≥1, split one tag bit from N−1 payload bits. Always output length N+1:

- Tag 0: iterate the actual base g twice on payload, producing y of length N+1. If y canonical, output the all-zero fallback; otherwise output y unchanged. This uses g uniformly, not oracle membership in its range.
- Tag 1: if N not equal to N(m) for any m, output fallback. Otherwise parse m bits f, a two-bit witness-type, padded unary length header of width w+1 and padded witness payload of width w, plus unused remainder. All this fits: 1+m+2+(w+1)+w=m+2w+4≤N. Require the header to be canonical 1^r0 followed by zeros, r≤w, and exact payload trailing zeros. Depending on witness-type, check actual malformed f (empty witness), actual falsifying assignment of f, or actual EF proof with physical length ≤m^k and valid original syntax/checker. Return e(f) precisely if one of these checks succeeds; otherwise fallback.

At N=0 define G_k(empty)=0, a finite exceptional length. Standard EF proof checker and valuation are actual FP, so the uniform generator is FP. Length overhead of e and seed framing depends on fixed k, never on proof truth. No oracle is used. If f malformed, the explicit first branch is necessary; omitting it would reserve an infinite trivial NP set of malformed hard codes.

**Exact range on the reservation.** For every f, e(f)∈range(G_k) iff f∈Easy_k. The tag-0 remap avoids the entire canonical region; tag-1 can output e(f) only on one of the stated actual successful checks. Conversely a genuine actual witness fits the paid physical fields; choose exact seed length N(m), prescribed tag and code, unary header, raw payload, zeros. This produces e(f), by deterministic checks. In particular, e(f)∉range(G_k) iff f∈Hard_k, with the original fixed exterior k. No choice of formula alias, proof exponent, or unbounded budget required. The abstract range proof `canonical_exact` and its negation are Lean-checked.

Outside the canonical region, for all nonexceptional lengths, any y not in range(G_k) is not in range(g²): if y=g²(x), y noncanonical, x has length |y|−2, so tag-0 seed 0||x would output y exactly. Finite short lengths irrelevant to NP immunity. The physical seed tag is essential: g² on N−1 bits gives N+1 bits, while a one-bit stretch would give only N bits and could not supply the same coverage.

## 3. Exact equivalence and direct EF lower-bound consequence

**Theorem.** Assuming the base g is strong,
    complement range(G_k) is NP-immune  iff  Hard_k has no infinite NP subset (Pure_k).

Proof:
- If Hard_k contains an infinite NP language A, e(A) is infinite NP: decoder is FP on canonical strings, membership checks A on recovered f; e injective. All its strings lie outside range(G_k). Therefore G_k cannot be strong. This direction does not require the base g to be strong.
- Conversely suppose Pure_k and L∈NP is disjoint from range(G_k). Split L into canonical and noncanonical parts using the FP recognizer. The noncanonical part (up to finitely many exceptional strings) is an NP subset of complement range(g²), hence finite by §1. The canonical part decodes to an NP subset of Hard_k by exact range; if infinite its FP inverse and injective e would give infinitely many hard formulas, contradicting Pure_k. Thus both parts finite. Lean `reserved_equivalence` checks this argument for abstract NP family closures and seed split; words and actual tag parsing above are external deterministic construction, not Lean historical EF code.

**Application**: Z2715 proves via exact finite ordinary signed Herbrand exhaustion that Pure_k suffices for the original cofinal hard-tautology sentence Ψ_k to be unprovable in ordinary PV₁. Accordingly if this explicit constructed G_k is strong, the same nonproof follows. External NP≠coNP ensures Ψ_k is standard true for each exterior k (otherwise EF p-bounded after finite exceptions), yielding genuine conditional two-sided independence of original Ψ_k. This is an explicit **single specified PCG hardness formulation of Pure_k** in the presence of one strong base generator, not merely a vague analogy between proof complexity and crypto. There is no assumption about auxiliary proof-system optimality. If k≤K, Hard_K⊆Hard_k, so strongness of G_k implies strongness of G_K under the base assumption; converse not established.

**Limit:** the known conjecture *some* one-bit FP generator has NP-immune complement does NOT imply that this new G_k has it. One-bit output length and sparsity of modification do not automatically preserve strongness. For example replace the base outputs at a reserved infinite canonical set by fallback and never use the actual Easy branch; that entire canonical P-decidable set is now in nonrange. Thus one cannot invoke a generic closure under reserving sparse sectors. Krajíček's specific gadget or ∨-hardness universality result is not a theorem that every constructed one-bit generator is hard against NP subsets. The equivalence precisely locates the extra conjecture; it does not show this much stronger specific-generator hardness is accepted consensus or follows from OWF. This is why a direct proof is still needed.

## 4. Mixed is genuinely different as an abstract property

The S₂¹ signed PIND route in Z2715 needs Mixed_k: every NP language avoiding the short-EF side has only finitely many tautologies. Pure_k only excludes infinite NP languages entirely composed of hard tautologies. Our reserved generator encodes **both** falsifier and proof checks; it does not establish Mixed.

Indeed under the base strong-generator assumption one has an abstract exact separation: set A=range(g) (NP), B=∅, Hard=(A∪B)^c. Pure holds by strongness, yet Mixed fails for the NP language containing all bitstrings, which avoids B but has infinitely many entries outside A. (Complement of one-bit stretch has at least half of all words at each sufficiently large length, hence infinite.) This is **not** an actual EF example; it rigorously rules out a generic implication from pair degree/immunity alone. Lean `pure_empty_of_strong` and `abstract_mixed_failure` establish it. Consequently a positive proof of our generator strength gives only prior Pure route for PV, not S₂¹ original 5.15. Removing that mixed-sign gap remains concrete.

## 5. A recognized cryptographic independence precedent: disjoint-disjunction selection, not arbitrary EF hardness

Krajíček's published LMCS paper linked above, §2, defines DD_P: given an actual propositional proof π of a variable-disjoint disjunction, find one tautological disjunct by a polynomial-time student receiving actual falsifiers of incorrect choices in a fixed number of rounds. Hypothesis ST asserts hardness for some strong proof system P. Lemma 2.2 derives ST from a strong one-way permutation against polynomial-size circuits. In §4 he explicitly forms a model of true universal PV having a P proof of a disjoint disjunction but every disjunct internally falsifiable, by KPT contradiction if the theory denied this. Therefore under the cited crypto hypothesis the exact **disjoint-disjunction choice principle** is independent of true universal-open PV (and genuine bare PV if same literal matrix), since it is standard true by disjoint assignment amalgamation. This is direct recognized precedent but not a new novelty claim: his paper's model construction already establishes the nonproof direction. It is distinct from fixed-degree EF lower-bound Ψ_k and ordinary class-collapse independence.

His Thm4.1 *also* requires affirmative Problem3.2 (model extension preserving old sharply bounded indexed witness truths, matching length sorts) to derive NP≠coNP from ST; the latter assumption is open in general true-universal PV, known variants for models satisfying BB/collection. No shortcut from this result to Pure_k/Mixed_k or EF5.14/5.15: the DD_P input is a proof of a specific disjoint disjunction, whereas the cofinal lower-bound KPT student may propose arbitrary hard tautologies and can ignore any candidate DD input. A reduction would have to transport actual proof input/assignment and all teacher replies into that unrestricted hard-taut source; none is given by disjointness alone. This supports not conflating generic finite KPT hardness from OWPs with the desired original EF theorem.

## Verification

ReservedPCG2763.lean: 9 clean principal outputs, 3 axiom-free, all other ordinary Lean axioms, no sorryAx. The abstract NP family closure theorem and exact tagged merger are checked; physical framing is the external uniform algorithm above. Finite controls 780 exact toy physical seed/reservation cases and four actual historical native selected EF proof/cap/truncation checks (not ordinary EF numbering). Toy g is deliberately not cryptographically strong, and these are framing checks, not evidence of NP immunity or the extra premise. No push.
