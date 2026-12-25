# Actual finite prime-modular network lower bound (Cycle 1034)

Four frozen modules, 19 kernel-checked named theorems. All use only usual Lean foundations, with minor lint warnings. This is a concrete circuit-tree lower bound, not an assumed resource compilation or an arbitrary-modulus ACC lower bound.

- **OppositeModNetwork** (7): exact same-size/depth substitution of a fixed q-slot suffix into a common-arity (p)-network. Lift finite seed averaging to the actual Boolean cube via the injective bit-value map. The error estimate is `count * p^r ≤ 2^n * size`. `finite_mod_impossible` combines the q residue indicators: for p,q distinct primes, ordinary network depth h, actual internal gate occurrence count G, if (r>0), ((r(p-1))^h≤d), (d+2s<n), (16(n-2s-1)^2≤n/2+1), and (8qG<3p^r), then no such network on (n+q) Boolean bits computes the zero residue of the full count modulo q. The q indicator approximants are allowed separate fixed seeds; error union bound and exact weighted character combination apply.
- **OppositeModAsymptotic** (2): actual eventual ordinary integer parameters at each fixed depth D and size cap (C(n+1)^B). Proof supplies finite integer exponential vs fixed polynomial domination via descending factorial and binomial sum, not an unproved estimate; (r=(lfloorlog_2nfloor+1)B+8qC+1), (d=(r(p-1))^D), (s=lfloor(n-d-1)/2floor). The threshold is explicit existence from the coefficient-polynomial bound. No real-analysis import needed.
- **MixedGateNetwork** (7): actual variable-fan MG Boolean/mod-p gate syntax padded to common arity K, using neutral true/false constants and out-of-range residues false. Read-slot substitution `R : Nat→Nat→Option I` relabels leaves to actual variables or false. Exact truth equation for every actual Boolean assignment translated by `R`; depth stays ≤D and internal gate occurrence count ≤(K+2)^D. The mod gate count is actual finite cardinality, preserved by true padding and reduced in ZMod p.
- **MixedGateModLower** (3): `eventual_mixed_mod_impossible_fin p q hpq C B D` proves for arbitrary sufficiently large ordinary (L), any variable-fan gate tree with (K+2≤C(L+1)^B), depth bound D, fan bound K, and any actual read-slot relabeling (R : Nat→Nat→Option(Fin L)), cannot agree with zero residue modulo q on every Boolean input. The Fin sum decomposition is hidden behind an exact cardinality-preserving equivalence. No assumptions on effective construction of the gate trees, no unproved asymptotics, no guessed circuit output.

The remaining model bridge is to show that the finite union of actual term-program candidate prefixes would give a permitted circuit for final residue. The main theorem here is strictly about prime (p), prime (q
e p); prime-power/other composite gates and unbounded depth are not covered. This is not a separation of TC0 from P or the conventional P vs NP statement. These four proof sources are self-authored by the independent auditor; independent from root author, not independent mathematical authorship of the four.

Source SHA256:
574c786f54e052ed86d42dc040fda5014cf3f0fa9a22e2200ba64a90724e8a75  OppositeModNetwork.lean
90fa73bacfa2c1b407181082afd1df36a542373ce4b0ddc0f55f7a7f03c9e132  OppositeModAsymptotic.lean
371471969b8fb3e30ef034221c43f452f9f621f7b661d0d093bb0842989be20f  MixedGateNetwork.lean
49c099ecfc04c1f938de38ba6f74cbea00fa3e1c5380e80202803fc6a3481634  MixedGateModLower.lean

## Completed model bridge (same cycle)

`MixedPortfolioLower.lean` now discharges the remaining explicit finite-avoidance premise using actual compiled Family realizers for every Program, actual modFormula checker, actual final row bit, and finite OR of all valid-and-zero candidates. Theorem `actual_finite_avoidance` proves the exact earlier premise; `opposite_prime_independence` and `opposite_prime_native_independence` then yield both syntax-level nonproofs over the corresponding literal V0 + source-prime grants. All are compiled and foundation-only. No fixed L₂ or conventional P≠NP claim. Independent source review and all targeted frozen replay in REVIEW_NINTH.md / NINTH_PASS_AUDIT.txt.

MixedPortfolioLower.lean final SHA f6b206328d18c593d13810a29be03e7fb6d2289e099fa06101d782e2cd9eec7a, 9 named theorems and 2 separately audited dependent definitions.
