# Z2723 — Pair-theoretic semantic-immunity screen; disjunctive certification; fixed-k S₂ extension

User direction: focus original Oliveira 5.14/5.15, no BRCP. We screen semantic Pure/Mixed against actual disjoint NP pairs and primary prior art, formulate a new proof-sensitive pair certificate assumption avoiding OPT, and verify the earlier S₂¹ result at fixed exterior degree. No unconditional result or consensus premise.

## 1. Actual disjoint NP pair and credibility

Fix actual ordinary EF syntax/checker and exterior k. Let A={formulas with a falsifying assignment}, B={formulas with an EF proof of length≤|φ|^k}. Both NP, disjoint by EF soundness. A is SAT-side. This is the fixed-cap restriction of canonical disjoint NP pairs (usual pairs have independent unary proof bound). Primary references: Glaßer–Selman–Zhang [Canonical disjoint NP-pairs of propositional proof systems](https://doi.org/10.1016/j.tcs.2006.10.006), 2006; Razborov [On provably disjoint NP-pairs](https://www.brics.dk/RS/94/36/index.html), 1994.

Z2715 Pure_k means complement of A∪B has no infinite NP subset. Mixed_k is exactly inclusion-maximality modulo finite of A among NP sets disjoint B. Indeed for arbitrary NP L disjoint B enlarge by A; NP union remains disjoint. Conversely every NP enlargement is a permissible L. No claim of strictness Pure vs Mixed for actual EF.

Mixed + P≠NP forces the fixed-cap pair P-inseparable: P separator S with A⊆S⊆¬B has S\A finite by Mixed, hence A∈P by finite-variation closure. A is NP-complete, contradiction.

**Generic degree obstruction.** Tag any disjoint NP pair by 0. Prepend 0 / strip first tag are reductions both ways preserving promise degree, all degree invariants (P-inseparability, completeness). Unused tag (1,x) supplies an infinite P subset outside both tagged sides, so analogous Pure and Mixed fail. This is an abstract degree counterexample, not actual EF counterexample or relativization of original Oliveira. Recognized existence of P-inseparable disjoint NP pairs or no complete disjoint NP pair therefore cannot mechanically imply the immunity through degree alone. Need literal EF-specific property. No implication supplied from crypto, LWE, OWF, PH noncollapse, P≠NP.

## 2. Primary literature warning and quantifier issue

Hsieh–Jain–Li–Mathialagan [TR26-098](https://eccc.weizmann.ac.il/report/2026/098/download/), Def4.27, Assumption2, define proof-sensitive certification: every accepted formula lacks short EF proof and infinitely many accepted formulas are taut. Accepted nontautologies are explicitly allowed. This is our Mixed only after replacing T-provability by semantic soundness. Section6.1 Proposition6.2 [warns against this semantic replacement](https://eccc.weizmann.ac.il/report/2026/098/download/#page=44), invoking the expected nonoptimality of EF; Remark6.4 repeats it.

An apparent quantifier gap in the displayed justification: Proposition6.2 gives FP tautology generator hard at fixed degree k for infinitely many n (via reflection of another proof system). Following paragraph proposes verifier accepting every generator output. Infininitely often hardness does NOT alone establish that every accepted output lacks short proof: need eventual-all-hard generator or a recognizable infinite hard subsequence with sound restriction. This does not invalidate stated i.o. proposition; we flag the inference as written, not exclude a separate stronger argument. Simple odd/even kernel checks logical failure. Even without establishing the authors' semantic implication from i.o. alone, their explicit credibility warning prohibits calling Mixed standard or widely accepted.

## 3. New proof-sensitive alternative: bounded disjunctive certification

Define **NoPair_k(T)** for fixed sound T extending ordinary PV and actual standard propositional translation correctness/EF soundness. It excludes NP checker accepting pair (φ,γ) with witnesses, such that:
1. Along accepted pairs both genuine tautologies and both sizes jointly unbounded (for every m a pair of tautologies with min(|φ|,|γ|)≥m).
2. T proves uniformly over every accepted witness

    EF-LB_k(φ) ∨ EF-LB_k(γ),

where EF-LB_k means no original ordinary EF proof at that formula's physical |formula|^k cap. No tautness required of arbitrary accepted pairs, no fixed choice of hard side. Certificate width polynomial in combined pair length. NoPair implies original proof-sensitive NC_k(T) by duplication: singleton verifier duplicated to pair; reverse not shown. This is a proof-sensitive generalization of the recognized hardness certification conjecture, not semantic immunity or a consensus assumption.

**Finite-exhaustion theorem under NoPair, without OPT/Pure.** For fixed signed finite student of Z2675, suppose completed legal transcripts noncofinal. Choose least exhausted j, cofinal predecessor support and fixed cutoff N. For any n≥N and actual legal j−1 prefix, the actual next φ and actual guard γ=NOT-Cook Reach_j are both genuine tautologies, sizes≥n. NP certificate guesses n and predecessor prefix, recomputes both exact formulas; no guard proof q required. T proves disjunction by actual append/Cook correctness: if short proof p of φ and short proof q of γ both exist, p is legal to append; actual polynomial witness map gives falsifier of γ from resulting valid prefix; EF soundness contradicts q. Hence T-provably not both short. Use same actual T-local append/EF soundness required by Z2675. The standard PV-provable propositional translation correctness is cited explicitly in Oliveira Lemma5.9; we rely on the ordinary external theorem where applicable, not a fresh verified complete native compiler. If source doesn't supply uniform T transport, retain as explicit gap. Standard-only equality is insufficient.

PV: hypothetical proof Ψ_k gives such finite student, hence NoPair_k(T) implies original nonproof. S₂: signed strict-PIND compiler of Z2675; cofinal terminal B-meta flags give original singleton certification with infinitely many true taut output instances (could also accept nontauts); duplicated violates NoPair. Otherwise no cofinal full transcripts; apply disjunction. Thus NoPair also implies S₂¹ nonproof of original Ψ_Q and fixed Ψ_k. No OPT or semantic immunity; stronger proof-sensitive certification condition and actual T uniform append/soundness proof. No derivation from recognized ordinary crypto assumed.

**Actual object kernel:** DisjunctiveObject2723.lean imports historical BinaryPVProof.Derives. Given genuine two-free-witness contradiction derivation under prefix Γ, exE twice yields actual not-both-exist, then classical DNE yields disjunction. smallBody names actual formed Code2 checker, length-bound cap term and one, with literal de Bruijn contexts. This is genuine object logical assembly, not semantic-only implication. Uniform arbitrary native compiler append/EF-soundness derivation is still explicit proof input.

## 4. Pair-to-singleton cap barrier

If both formulas are taut, try θ=φ∧γ. EF projection gives proof of each with polynomial overhead. This converts disjunctive k-hardness into singleton ℓ-hardness only if projected proofs of every θ proof≤|θ|^ℓ are guaranteed to fit both old caps. If physical sizes are linearly comparable and projection overhead exponent e fixed, take k sufficiently above eℓ, allowing constants and large length; legitimate size-restricted bridge.

But full exhaustion guard uses explicit final candidate p of φ up to old cap |φ|^k; standard dense Cook representation pays at least candidate bit count unless independent sound compression available. Hence |γ|≥|φ|^k in this direct encoding, |θ|>|γ|, and any ordinary proof of θ has size≥|θ|. Even a linear projection bound cannot ensure extracted φ proof fits its old cap; a separate length-shrinking compression theorem needed. Padding φ grows the original paid domain, not a resolution. This is a barrier to size-accounting argument, not impossibility of any clever projection. Actual cap inequality Lean-checked.

## 5. Fixed exterior-degree strengthening of S₂ route

Z2675/2715 compiler used target Q only so fixed ℓ-short EF proofs are legal bad teacher replies sufficiently far out. For original fixed k≥ℓ this is true immediately. All D/W and mixed PIND query certificates still use exterior ℓ. Thus **Mixed_ℓ** implies S₂¹ cannot prove original fixed-k Ψ_k for every k≥ℓ (as well as Ψ_Q); similarly NoPair_ℓ(T) or named NC_ℓ(T)+Pure_ℓ with actual T transport. For k<ℓ no conclusion. Prior Z2715 Pure_k alone is only PV nonproof, not S₂ terminal flag exclusion.

Adjoining true universal-open LPV sentences to target does not spoil these nonproof results: hypothetical proof uses only finitely many, universal Herbrand/strict-selector expansion includes them, every standard legal play satisfies them. Therefore Mixed_ℓ yields genuine conditional S₂+true-universal-open model of ¬Ψ_k at k≥ℓ; Pure_k gives PV+true U variant. This is internal eventual EF proof upper bound at fixed exterior exponent for modeled tautologies. Root coordinating neutral padding/proof-projection to extend eventual bound to internal ordinary EF polynomial bound with existential coefficient (possibly nonstandard). Standard NP≠coNP supplies standard falsity of ordinary EF polynomial bound; still need exact modeled machine/proof checker/formula mapping, not automatic encoding-invariance.

## 6. Verification

PairImmunity2723.lean nine clean outputs, four axiom-free: inclusion maximality equivalence, mixed⇒pure, separator finite variation, bidirectional tags, reserve gap failures, i.o. vs all, all-output soundness requirement and explicit cap arithmetic. DisjunctiveObject2723.lean four clean actual object Derives outputs, zero axiom-free. 13 total/4 free, no sorryAx. Complexity closure and finite student application are mathematical arguments, not fully serialized entire Herbrand compiler.

Native controls: 3,072 finite tagged-promise reduction comparisons,1,536 reserve entries; original historical selected EF-style fixture (not original ordinary numbering) all128 cap-7 proof codes rejected, actual raw blocker guard all128 assignments rejected, source cap7 bits, guard raw16,897 bits, selected accepted historical proof239 bits. Illustrative physical inflation, not asymptotic EF hardness or proof encoding invariance. No push.
