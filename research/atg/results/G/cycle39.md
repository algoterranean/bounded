# G39 · Quantifier audit of PI-45–47

Cycle 39. I pass the two-sided claims for the stated bases with the [v1 quantifiers](../L/cycle22.md). This is an analytical review under the [contract](../../baseline/Track_A/WORK_ORDERS.md), conditional only on the earlier installation and circuit estimates in the ledger. The independence results use no complexity separation hypothesis. A formal derivation of either polarity in the corresponding base would falsify the relevant independence claim.

## Common length versus individual choices

In [PI-45](../../proofs/common-failures.md) the order is threshold, program-size bound m, admissible exact formula length n, one good pair, every table of size ≤m, then every candidate trace. The slot for (m,n) is fixed before deciding which terms to exclude. The term choosing the table may depend on this very slot. Conditional on the formula alone, however, at most one of the ≥2^(2m) planted selector words matches each deterministic successful output. Taking the union over all fewer than 2^(m+1) possible raw programs first covers that dependence.

The unplanted calculation requires a different order. Freeze the plant and all other data, leaving exactly R=4m fresh bits. On any flagged input, at least δR flips must change the flag, the terminal parity, or a codeword. If all output sensitivities are ≤L, at most 2L flips affect the two scalar bits. Every remaining flip changes ≥δR selector bits, hence there are at most RL/(δR) such flips. Since L is polylogarithmic in W and m≥W this is impossible eventually. The restriction proof of the tail in PI-45 holds even when the input-dependent table changes on a flip. Only the correctness of flagged values is used at the two endpoints. The negligible bound permits a union over polynomially many slots and a fixed finite list of simulated terms. A union over raw programs at this second step would be unjustified.

## What the two models give

Write C for C(100000). For the [X26c](../X/cycle26.md) bound N and bit-length surplus, a consistent assignment of the established model properties is

| Construction | C | (L⁻)^∞ | Cap(N) | Q | EvQ |
|---|---|---|---|---|---|
| Independent banks followed by fresh term requests | true | true | true | true | true |
| Banks combined with cofinal PI-34 installations | true | true | false | false | false |

The first line uses [PI-43](../../proofs/comparison.md) and the short requests in [PI-47](../../proofs/negative-caps.md) together. In each fixed finite fragment all dimensions can be fixed in advance. Initial banks are drawn first. A term requesting its own new pair can use earlier pairs but cannot use its fresh switches. Later trace terms can use those switches. On fixing later independent data their simulations are still shallow in each earlier unrevealed vector. For a fixed budget W all circuit sizes are polynomial with exponents determined by the fragment. For pure search conservation the input is fixed before drawing the banks and these estimates are uniform over the input. No standard computable sampler for nonuniform advice is asserted.

The second line uses the finite-fragment behavior of [PI-34](../../proofs/boundary.md). Fixing all external arrays for installation and separately fixing the coins for circuit tests permits a union of failure probabilities. Conditioning the latter tests on the installation event would invalidate that step. For nonstandard internal coefficients in the power variant the coefficient is fixed before the program. Its bound by W^D is absorbed by the gap to any fixed larger exponent below two at sufficiently large generator indices.

The table establishes independence over the shared assumptions. Cap(N) implies EvQ by the short branch, so it would be false to assert the same independence for Cap(N) after adding ¬EvQ. Neither line provides a countermodel to uncapped L⁻. For parity the trit construction supplies the fresh pairs separately. The PI-45 bank argument depends on low sensitivity and has no automatic extension to parity gates.

The checks in `python3 -B verify.py --lean` cover local arithmetic and serialized examples only. A remaining test is whether Q and ¬Cap(N) can coexist at the same near-square cutoff. The displayed two models do not settle this implication.
