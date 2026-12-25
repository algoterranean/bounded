# Z · One-page delta

**Claim.** With S = T + Δ consistent, where Δ denies a polynomial-clock SAT decider and T is PA or ZFC, the matched Rosser verifier agrees with v1 on every standard pair. S proves ungated L₂ and proves neither polarity of gated L₂ᵍ.

**Dependencies and proof.** Use the same M_S in every gate. Its elementary counter steps search for a Rosser counterexample. Consistency precludes a standard halt. S proves that no halt gives the original verifier, where Δ implies L₂. A first halt h leaves only lengths below h. Recursion in S builds one finite tree with q≤1+(2^h−1)(h+1) states including witness suffixes. Each gated yes-run takes n+1+max(1,ℓ) steps. This works for internal h. Thus S proves L₂ᵍ ↔ ρ_S. Rosser excludes proofs of each side. The verifier equality is a true universal axiom of U under Con(S), yet S cannot prove it. This is an engineered calibration only.

**Review.** L1, L2, L3, L3a and L3b pass for their specified assumptions. The natural bridge table in [scope](scope.md) is a separate review candidate. Z2 and NoRef₂ remain open.

**Next falsifiable lemma.** For the concrete decision presentation and one fixed implementation of S₂, a universal PV₁ presentation proves the two universal trace clauses for the initialized machine on every c,F — existence via the FP generated trace at d=K(|c|+1), and agreement of every passing trace with S₂(c,F). A model of the chosen presentation violating either clause refutes it. This tests translation only. It cannot settle Z2.

[Claim records and controls](claims.md). Mathematical audit only. The gate index is given by a symbolic PR construction, with no generated machine-code dump or proof-assistant certificate.
