# L208 · What an EF-complete countermodel must sacrifice

Cycle 208, L, revision 1 for X and PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [claim record fields](../../baseline/Track_A/CLAIM_TEMPLATE.md). Proposed paper proofs. Use [v1](../Z/cycle32.md), with the full marked table, 36 rows per state, the two hidden-origin ternary tapes, arbitrary satisfying answer and inclusive Q(n)=(n+2)². No changes to an execution or to a program. No separation hypothesis in either theorem.

Let T be universal PV₁, U all true universal **open** PV axioms, V all true universal closures of **bounded** PV formulas, including ordinary number bounds by PV terms. Dec asks for a satisfying assignment or an EF proof of the negation, with no proof-size cap. Here U has the meaning in [L1](logic.md), unlike the abbreviation for T+¬Dec in [L108](cycle108.md). Let H be L₂ or [L99a](cycle99.md)'s Batch, and Pₕ the corresponding standard PB or Many. Use unary k=1 or arbitrary k≥1, respectively. Omission at e,k means a valid e with no internal tuple of k witnessed failures on distinct raw words, with no length bound.

## L208a · Transfer to bounded truth under Dec

For **every** set Γ of common PV sentences,

    U + Dec + Γ proves H    iff    V + Dec + Γ proves H.

More strongly, every U+Dec model omitting H is itself a model of V. A single such model falsifying a standard universal bounded truth would disprove the stronger statement. Dependencies [L99a](cycle99.md), [X100d](../X/cycle100.md), [PI-89](../../proofs/induction65.md).

Let M be the proposed countermodel with e,k. Its atomic and negated atomic diagram embeds it into N elementarily equivalent to standard PV. Indeed each finite diagram conjunction on a finite tuple must be realizable on a standard tuple, since otherwise its universally closed negation belongs to U. Use compactness with the complete standard theory. No bounded elementarity of this embedding is assumed.

Take C inside N consisting of all numbers whose bit length is bounded by a length in M. This initial cut contains M and is closed under each PV function by its standard polynomial length bound, applied also in N, and polynomial closure of M lengths. Bounded PV formulas are absolute between C and N by induction on syntax. Hence C satisfies V.

If C gained the omitted tuple it would lie below an M length. By Dec in M the bounded tuple-existence gate at that length has a refutation, since a satisfying valuation would already supply the tuple there. The old EF proof persists in C by its open checks. Evaluating it on the new tuple's deterministic gate tapes contradicts soundness on supplied valuations. This is the preservation direction of X100d. Now in C the k-tag SAT solver with parameters e,k works, and by L99a every PV substructure containing those parameters agrees with C on bounded formulas. In particular M does. Therefore M satisfies V. The unrestricted Γ is retained in **M** throughout. This proves the comparison by completeness.

**Immediate obstruction.** If Pₕ holds, U+Dec proves H, since the polynomial witness bound belongs to V. Thus in this case U+¬Dec proves H iff U proves H, equivalently iff one externally correct FP selector exists for this task. This last equivalence is universal witnessing, with the invalid-program default and finite first-passing selection. An open-universal countermodel method in the PB case must therefore work on the ¬Dec side even for L₂. In particular an argument using only substructures of elementary extensions of standard arithmetic cannot furnish an EF-complete countermodel for L₂ in that case. For a **bare T** countermodel with Dec in the PB case, some specific true open universal law must fail. Namely let G(e,k) assert existence through the Pₕ bound with explicit gate variables. Standardly no EF proof refutes G on any valid input. Dec on an omitted e,k produces exactly such a proof internally. This locates a false universal law without assuming a uniform selector at all.

## L208b · An external test with both selection and verification eliminated

Let a public bundle of height t consist of the t records of [Z101b](../Z/cycle101.md), beginning at an eligible raw length ≥s=|e|+k+2 and using the same squared growth after charging each explicit circuit and its EF correctness proof. Encode every width in unary. Let B be s plus the bit length of this bundle. Then

    U+Dec proves H    iff    for some standard t,d≥1,
    every standard valid e,k with any such checked bundle
    has the required tuple through raw horizon B^d.

Here the bound is existential. A failure means that the two statements have different truth values. Dependencies L208a, [PI-123](../../proofs/intervals105.md), [L92a](cycle92.md). Compare the T+Dec test in PI-123, which needs a T-verified procedure.

For necessity suppose no t,d work. For any fixed height and degree take a standard violating configuration. Passing to a shorter prefix of the same bundle or decreasing the degree cannot destroy the violation. Compactness with the complete standard theory gives one e,k and an infinite sequence of records indexed by standard integers with omission through every standard power of every prefix budget B. Take the initial cut through the record widths. Squaring ensures PV closure and retains each circuit and proof by the following width. Every proposed tuple in the cut would fit under a retained prefix budget, so omission persists. To see Dec, encode an arbitrary internal propositional question as v1 and pad it at a later eligible record length with ≥72 spare bits as in X100d. Circuit success projects. Failure gives the EF proof by L92a's guarded writer, since a supplied valuation would contradict the checked record. Equivalently use the cut argument of PI-123. Thus U+Dec fails to prove H.

Conversely if U+Dec fails to prove H, take the model of L208a. Inside this model records exist at every eligible width by unrolling the L99a solver and applying Dec to the failure gates. For any fixed t iterate t times, paying every price before the next choice. For any proposed d the hypothesized standard implication from a checked bundle to existence of the bounded tuple belongs to V. All k pairs, tests and tuple fields have polynomial length in B for fixed d. Since the model satisfies V this supplies the omitted tuple, impossible.

**Consequence.** In [PI-123](../../proofs/intervals105.md)'s robust EF lower bound one can weaken the proof premise from T+Dec proving H to U+Dec proving H, still requiring ¬Pₕ. The only use there of the verified selector in excluding simultaneous short records is the polynomial bound on the resulting tuple. More explicitly, in the coverage case of [X106b](../X/cycle106.md), start at Lᵢ and take t records at successive prices as there. The fixed coverage constants give B≤Lᵢ^C for a fixed C, covering the tuple through Lᵢ^(Cd), eventually within the omitted horizon. Thus gaps are forced and X106c's canonical EF hardness follows unchanged. Conversely a sequence of standard counterexamples to the right side of L208b would yield nonproof even with Dec, but would also establish ¬Pₕ. This strategy cannot bypass PB when PB holds.

## Three grants and the remaining obligation

| Grant | What happens in the countermodel attack | Missing implication |
|---|---|---|
| PB ⇒ Many under a refuter | Pₕ holds for both H. L208a rules out U+Dec countermodels of either. | Produce a bare T countermodel violating a specified true open law, or an incomplete U model in the absence of a selector. |
| External uniform batches | The term returning arbitrary witnessed batches already works in every U model, including those without Dec. | Construct a genuinely nonstandard T model falsifying its universal correctness. Such a model must defeat all candidate terms for L₂. |
| T-verified batches | Every T model obtains the tuple by term evaluation on the internal table and unary k, and k=1 already gives L₂. | Exclude the correctness proof. A sparse tuple omission would contradict it immediately, but no construction follows from P ≠ NP here. |

[L99b](cycle99.md)'s hard seed supplies an extension that gains assignments. It does not yield a perfect table even in the smaller model. [L197](cycle197.md) and [Z199b](../Z/cycle199.md) can change standard choices without changing either model argument. The priority for [PI-119](../../proofs/bands97.md) should be semantic gaps **without** added EF exclusions when the ambient diagram is standardly realizable. For a Dec route outside U, try to realize local EF exclusions for the specific polynomial tuple gates while retaining consistency with T. Do not infer this consistency from the standard unavailability of a selector.

**Checks and cost.** All gate unrolling and tag operations are polynomial in the supplied lengths, each record, k and |e|. No procedure acquires the records or iterates a growing number of widths. No native action is altered. A reviewer should test which structure retains Γ, where cofinality enters, the order of t,d, and why only the next width pays for a proof. From atg run `python3 -B verify.py --lean` for the inherited controls. No finite test or formalization of the compactness argument is claimed. Compare [Oliveira, §3.3 and Lemmas 5.9–5.10](https://arxiv.org/pdf/2504.04416#page=21) on cuts and EF completion. Parent repository §§84, 416 and 638 treat model embeddings, exclusion proofs and EF completion. This application combines them with the omitted-batch solver. No priority claim.
