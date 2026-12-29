# ROOT1751 — Polynomial semantic menu universality collapses PH; exact one-sided certificate-width boundary

## Result and relevance

ROOT1743 enables fixed-standard-degree coverage through geometric menus plus genuine checked witness transport to representatives. It allows exponentially many literal inputs to share a representative. There is, however, an exact restriction on how universally one can hope to obtain this by **ordinary sound checked semantic compression on the actual standard inputs**.

We prove: if, for every sufficiently large actual input length n, every genuinely UNSAT raw CNF of length n has a short actual checked forward transport into one of polynomially many genuinely UNSAT representative formulas of polynomial length, then coNP⊆NP/poly. Hence PH collapses to level at most 3 by Yap's theorem (primary: C.-K. Yap, *Some consequences of non-uniform conditions on uniform classes*, Theoretical Computer Science 26 (1983), 287–300, [DOI](https://doi.org/10.1016/0304-3975(83)90020-8), [primary abstract/theorem summary](https://www.sciencedirect.com/science/article/pii/0304397583900208)). This remains true if the menu contains SAT representatives too and only an actual, unbounded-size reverse witness implication is promised for each assigned target. Neither the representative label nor the transport needs to be found by a uniform algorithm. No hardness assumption is used in the implication. In particular the user's favored noncollapse assumption rules out this universal actual standard form of the proposed menu route.

This is NOT a no-go for selected-model fixed-degree positivity. Model-relative negativity of representatives may differ from their ordinary actual satisfiability, and coverage on selected array transcripts need not quantify every actual raw key or every ambient input length. Those distinctions are essential.

## 1. Actual transport relation

Fix the actual legal marked raw CNF encoding, with genuine SAT witness check Val. It is polynomial-time decidable to test legality, and has a fixed ordinary polynomial Cook compiler from any ordinary finite CNF. Use the same checked forward transport interface as ROOT1743 §6 and Z1734: R(F,G,d) checks literal F,G, explicit marked witness map T, and genuine ordinary EF/ER proof of the exact counterexample CNF for Val(F,w) ∧ ¬Val(G,T(w)); all circuit wires, markers, evaluation and proof fields genuinely represented. There is one standard polynomial-time verifier for this interface. Only the ordinary standard soundness implication is needed:

    R(F,G,d) ∧ SAT(F) ⇒ SAT(G).                 (1)

The theorem is also valid for any one fixed ordinary FP relation R with (1), and therefore does not depend on the special encoding once its standard NP completeness is established.

Choose fixed polynomials a(n), b(n), d(n). Suppose for all sufficiently large standard n there is an actual list B_n with total encoded size ≤a(n), each entry G legal and of length ≤b(n). Suppose every actual legal UNSAT F of length n has some G in B_n, certificate z of length ≤d(n) with R(F,G,z), and G is UNSAT in the actual standard sense. Equivalently, the assignment to G may promise a genuine reverse witness implication SAT(G)⇒SAT(F); since F is UNSAT, it makes G UNSAT. No quantitative or algorithmic reverse guard is required. Unlike a both-direction Cook reduction, the verifier will not check or use the reverse implication itself.

One polynomial cardinality bound plus a polynomial bound on each raw representative size gives polynomial total menu encoding, so formulation above covers ROOT1743's fixed-c geometric family when paid size n+p is polynomial in actual input length and universal over input lengths.

## 2. Construct the nonuniform nondeterministic decider

For each n choose one such list and hardwire the subset A_n={G∈B_n: UNSAT(G)} as polynomial advice, with ordinary raw frames. The advice need not be efficiently computable: nonuniform complexity allows arbitrary chosen actual strings. Importantly it contains no signatures, cryptographic key, or claimed short absolute refutations. Its only role is to identify genuinely UNSAT representative formulas.

Given actual legal F length n, the fixed verifier guesses a valid advice entry index and z with |z|≤d(n), obtains literal G from A_n, and checks R(F,G,z). For illegal inputs, use the ordinary convention for the UNSAT language (check legality separately). If F is genuinely UNSAT, the hypothesis supplies such G,z. Conversely if F is genuinely SAT, (1) and actual UNSAT(G) exclude every accepting guess. Finite exceptional lengths can be hardwired independent of all longer n. Time polynomial in n, including advice read and literal checks; advice length poly(n). Thus UNSAT ∈ NP/poly. Ordinary polynomial reductions from every language in coNP to raw UNSAT and padding/advice packing for all possible polynomial output lengths yield coNP⊆NP/poly.

Yap proves that collapse of the nonuniform polynomial hierarchy at level i>0 gives collapse of the uniform hierarchy at i+2. Here coNP⊆NP/poly gives coNP/poly⊆NP/poly, by composing two polynomial advice tables over polynomially many lengths; taking complements gives equality. Consequently PH=Σ₃ᵖ (or lower). This old implication is not claimed novel. The contribution is the exact translation of universal genuine checked semantic menu coverage, including only one bounded proof direction and arbitrary advice, into its hypothesis. The primary paper abstract directly states the hierarchy implication; no stronger collapse level is needed.

For intuition, correctness of guessed nondeterministic UNSAT advice can be checked in Π₂ by testing terminal constant answers and both directions of the SAT self-reduction on padded subformulas. Then a Π₃ instance has its innermost coNP test replaced by the NP checker with guessed correct advice, giving Σ₃. This is the usual advice-correctness mechanism behind the collapse; the cited theorem supplies the full standard proof.

## 3. Quantitative and stronger variants

Define the semantic-menu cost C_d(n) as the minimum total encoded bits of an actual finite list of genuinely UNSAT raw formulas G of length ≤n^d (include polynomial framing), such that each actual legal UNSAT F of length n admits an actual R(F,G,z) with |z|≤n^d to one of these G. If no cover exists set +∞; for sufficiently large d ordinary identity witness transport gives an exponential upper bound by listing all such F. Definition does not require a uniform construction.

Under PH noncollapse, for EVERY fixed d and every fixed e, infinitely many lengths n satisfy C_d(n)>n^e (possibly infinite). Otherwise all sufficiently large lengths have polynomial advice with those same fixed d,e, contradicting §2. Thus even a globally selected poly-size menu of actual UNSAT hard targets cannot solve the ordinary all-input semantic compression problem under that hypothesis. In particular a single polynomial-length actually UNSAT target G_n with all such short relative transports cannot work eventually at every length for any fixed polynomial degree. A choice of G depending on F is not a one-entry menu per length and does not imply this lower bound.

If a deterministic ordinary FP map actually finds the menu entry and its sound direction (or otherwise uniformly computes an actual SAT-equivalent representative), then the menu's actual Boolean truth bits suffice to decide SAT in P/poly. This strengthens the resource implication to NP⊆P/poly (Karp–Lipton). If instead each needed UNSAT representative can itself be certified by a fixed absolute FP-sound NP proof checker with polynomial-size certificates in n, then concatenate an actual short forward transport and actual absolute negative certificate. This requires no trusted advice, giving UNSAT∈NP and hence NP=coNP. The number of distinct representatives no longer matters for this last inference, provided each needed representative/record is within the fixed polynomial cap. One must not infer that a menu of arbitrary true UNSAT formulas comes equipped with any such short absolute negative certificates.

All assertions are about exact actual standard SAT/UNSAT and genuine ordinary proofs; no assumed uniform enumeration of true UNSAT entries.

## 4. Why the arbitrary high-response syntax version meets this barrier

A fixed raw query term can read a block of a long higher-rank nonce or response and return that block as a purported raw F, with legality checked. For a fixed lower context and a nonce length at least n, all n-bit raw inputs are realized as the first n bits of some permitted ambient nonce. If the higher table contains an honestly signed token for an exact query with that nonce, every such prefix is still achievable by some honest standard signature request (same key, chosen nonce). A universal presentation over **all** allowed high-response assignments therefore includes *every legal raw F of that length*. The exact-key menu already fails by counting. The checked semantic-menu variant would avoid that counting argument, but if it supplied a genuinely SAT-equivalent target (reverse actual witness implication) and a short genuine forward R for every ambient assignment, it meets §1 when lower parameter and output lengths are polynomially related, and thus collapses PH. This argument applies to even one sufficiently expressive raw-output term over all assignments and every sufficiently large n, not merely to a countable union of all LPV syntax.

Geometric bins can be handled by fixing a bin r with target n at that raw scale and security m polynomially comparable to n; the fixed bound m^{cr} and fixed gate/exponent imply poly(n) bit length. If the construction works for all sufficiently large security m but only polynomially sparse output lengths, apply ordinary padded raw CNF coding with polynomial overhead and select security m polynomially related to each original input length. The implication requires such an actual coverage of all sufficiently large ordinary lengths after padding; if not, only a corresponding often/robustly-often nonuniform statement follows, not uniform PH collapse.

Do not overstate: in the genuine rollback strategy, only a selected actual transcript is retained, and the eventual model's ordinary LPV term hull omits some actual ambient witnesses. Same raw menu target can be internally UNSAT while ambient SAT, so the actual negative-label proof of §2 does not apply to mere model-relative coverage. Even if all actual transports in the selected model are standard sound, a representative for an ambient SAT input can be ambient SAT and internally negative; a menu method may intentionally use such protected targets. More importantly selected-diagonal coverage of each fixed raw term can fail to range over all actual input strings at the same n. A restriction to those selected histories, rather than universal semantic normalization of their possible ambient outputs, is the right remaining route. A standard true all-input projection theorem would be too strong under PH noncollapse.

The robust principal-cut branch ROOT1727 assumes unestablished robust NP/subpoly advice, not all-length NP/poly. An all-length collapse result does not refute that hypothesis just by citing PH noncollapse. R1750 studies stronger a.e. nondeterministic pseudorandomness restrictions separately.

## 5. Research consequence

The affine-gadget exact projection of G1745 and root geometric menu bound remain valuable as genuinely restricted families, also potential ingredients of proof-specific normalization. But a straightforward universal extension with actual forward and reverse ordinary transport for all high-array possibilities would conflict with the user's favored PH noncollapse. For independence, seek:
- selected-transcript rather than universal-ambient menu coverage;
- model-internal negative common targets that need not be actually UNSAT (as Z1738/L1739);
- one-sided genuine forward transport and a separately justified model-relative criterion ensuring target negativity, instead of global actual SAT equivalence;
- recognize proof-specific families without requiring coverage of arbitrary raw-block extraction.

This is a substantive constraint on the proof strategy, not a claim of full fixed-degree coNP independence or new standard PH separation.

Local Lean verifies the one-sided sound transfer and finite table certification, and Python checks finite abstract coverage/advice selection under various polynomial menus. These are not machine formalizations of asymptotic complexity or Yap's theorem. No push.
