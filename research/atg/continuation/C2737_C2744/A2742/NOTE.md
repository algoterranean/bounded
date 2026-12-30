# A2742 — Remove threshold from raw verifier; keep conventional coefficient

This advances the *statement* of the preceding conditional independence, not the credibility of Mixed. No BRCP/coverage work.

## Exact theorem (external mathematical assembly)

Let U be the true universal-open fixed FP theory, T₂ full Buss bounded induction. Assume Mixed_ℓ and NP≠coNP, with Mixed as in Z2715 and fixed exterior degree k≥ℓ. By ROOT2727/A2726/ROOT1871 there is a T₂+U model M with represented threshold word p and a fixed exterior EF exponent above that threshold. ROOT2727 proves ordinary neutral-padding projection: append the fixed standard Frege conjunction projection (φ∧T_p)→φ to a proof of the padded tautology, then MP. Given original ordinary EF numbering, fixed propositional/Tseitin translation and, where needed, fixed ordinary polynomial simulation to the chosen historical p-equivalent EF calculus, this supplies an actual *unpadded* accepted proof of F refuted by EF. These standard maps have universally true open checker and size implications in U. The result is a fixed exterior k' with proof length ≤(|p|+|F|+2)^k' for every internally negative legal raw F.

Crucially the verifier itself now receives **only F and q**, not p. In our literal archived wrapper encode [[],F,q], the empty first field is a fixed placeholder. Let r be one fixed standard decision routine implementing the exact chosen EF verifier on these fields; the actual record constructor is unchanged historical PCMClocked.decisionProduce. Its exact full history verifier is rawAccepts. This includes all trace bits, the clock rectangle and unary time, not just elapsed steps. CoefficientRaw2742 proves for one fixed exterior K independent of p,F,q that all such records fit

    |c| ≤ (|p|+1)^K (|F|+2)^K.

Thus there is a single internal numerical coefficient C=(|p|+1)^K, **not** a parameter input of the machine, such that the ordinary raw verifier satisfies

    ∃ C ∀ legal F [Unsat(F) ↔ ∃ c (|c|≤C (|F|+2)^K ∧ rawAccepts(r,F,c))].

Soundness in M comes from actual fixed verifier truth and original EF soundness in U; it does not require p. Completeness comes from the unpadded proof projection just above. The physical history compiler needs the represented original proof and raw formula only. Its generating fp operation is polynomial in those inputs, irrespective of size relative to F. On represented p the upper-bound payment is justified by the original model construction; no unary representation of an arbitrary existential coefficient is postulated.

In the standard model C is standard, so this statement would put UNSAT in NP by guessing at most C(n+2)^K bits and checking the fixed standard verifier. NP≠coNP refutes it. Soundness of T₂+U and existence of M therefore yield both nonproofs. This is a conventional coefficient/exterior-exponent fixed-verifier independence formulation, conditional under the SAME Mixed+NP≠coNP premises, not a proof of P≠NP independence. The ordinary fixed EF verifier without the explicit physical history wrapper is already EFB_r in ROOT2727; the new bridge is **full native physical record charging with the parameter eliminated from actual input**, not novelty of proof projection. The raw-only fixed STANDARD coefficient remains impossible as A2734 explained. For any standard numerical coefficient C0, true universal U contains the standard unrefutable counterexample for that fixed cap; hence C cannot be bounded by a standard numeral. Conversely a bare model with existential C may not have a represented length carrier for C and need not yield the ROOT1871 T₂ expansion. The argument constructs the stronger model first and projects the statement, not the reverse.

## Remaining credibility gap

The proof-sensitive Mixed/Pure route requires more than familiar NP≠coNP or OWFs. This cycle has no new implication from those familiar assumptions to Mixed. CRT LogLog transfer requires the cutoff in its actual polynomial core (Z2731); using a merely internally large cutoff in a non-poly-closed log length cut cannot produce the represented pad and proof. Computationally sound arguments cannot be substituted for the globally sound EF verifier. The parameter-elimination above is not a route around those facts. A proof of Mixed's needed source-specific consequence, or a separate actual CRT model with core cutoff, remains open.

## Verification

Five checked principal Lean declarations (normal propext/Classical.choice/Quot.sound only), importing exact prior ExteriorCap and original historical PCM definitions. pay_to_coefficient, raw_record_bound, raw_accept_sound, raw_coefficient_complete, bounded_anchor_coefficient. The fixed ordinary proof projection and verifier compilation are external supplied universal-open identities; no freshly serialized ordinary EF projection prover or whole original nondeterministic machine build claimed. No commit/push.

Replay (from repo):
    LEAN_PATH=/tmp/a2726:$PWD/../recovered-cache/unpacked/seven-2417/olean ../toolchains/lean-4.26.0-linux/bin/lean research/atg/continuation/C2737_C2744/A2742/CoefficientRaw2742.lean
Prior /tmp/a2726 rebuild from C2721_C2728/A2726 in order ThresholdPad, FixedRecord, ExteriorCap.
