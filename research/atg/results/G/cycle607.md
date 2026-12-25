# G607 — Actual stable-stage moment extension and range-restoration consequence certificates

Loop46 assignment is to diagnose G591's actual ground-stage local parity/rank geometry after restoring real first-row append bit-range constraints. No new **fully authenticated** native PV ground roots were available for this run; range610 is the actual emitted stable conditional extension, with four exact R598 proposed native definition/range records and no authentication upgrade. Arithmetic roots remain reviewed. Results below are exact Boolean statements of those immutable manifests, not claims of bare PV theorem authentication, full/cofinal stage SAT, or evidence of the endpoint.

## 1. Exact fixed-old-dual projection test

`experiments/extension607.py` extends G599. It verifies the old certificate independently, binds both actual stage JSON/DIMACS hashes and old dual hash, verifies exact stable variable/clauses/source-record prefixes (not just semantic similarity), and tests preservation of **all old squarefree moments** at fixed order k. Let E₀ be the old monomial space, E₁ the space of all monomials involving a newly added variable. Each new-stage Macaulay column is written u+v, u∈E₀,v∈E₁. For fixed normalized checked old λ₀, finding an extension is exactly the finite affine system

    μ(v)=λ₀(u)     for every new-stage column u+v.

Necessity is the annihilator condition; conversely any solution defines λ(u+v)=λ₀(u)+μ(v), normalized and annihilating every column. Old columns entirely on old variables are already verified by λ₀. However new-variable multipliers of old clauses must not be skipped. The implementation enumerates every previously unverified reduced external multiplier, with actual stable clause IDs; the exact incremental count is full generated count minus old generated count. Newly added clauses are prioritized, and all genuinely new multipliers of old clauses follow.

Bit-packed Gaussian elimination on projected E₁ columns tracks RHS and original clause-multiplier XOR provenance. If a projected combination has zero vector but RHS one, its actual original polynomial sum uses old variables only and λ₀ evaluates to one; this explicitly refutes extension of this particular λ₀, **not** the existence of another dual or stage satisfiability. If consistent, solve ascending pivots and set free new moments to zero. Independent verify mode checks either the actual original column sum/old λ₀ parity, or the full combined λ annihilation on every literal multiplier (including G599's analytically redundant zero/internal ones) and old restriction. Algebraically this is the exact criterion that λ₀ annihilate span(A_new)∩E₀. No rank theorem for arbitrary local clause subsets is assumed.

Precharges include incremental reduced column and expansion visits, actual active new rows, and packed basis/RHS provenance upper bound min(R,C)(R+C) bits for R active new rows and C incremental columns (additional Python metadata charged). Full independent verification has its own literal multiplier/term caps. The script fails closed on cap, does not call a cap failure an obstruction.

## 2. Actual range610 stable extension, order 1 and resource stop at order 2

Old `experiments/ground_stage/combined597_stage`: 505 vars, 12371 clauses, actual G599 duals k=1/2. New `experiments/ground_stage/range610_stage`: 945 vars, 34698 clauses, 42 terms; exactly four added native conditional roots `R598.hi`, `R598.lo`, `R598.bit.range.hi`, `R598.bit.range.lo`. Stable variable, clause and source-record prefixes independently checked by the extension script. Root separately verifies a full Boolean satisfying assignment/term quotient, but conditional PV provenance remains unchanged.

At k=1:

* 55 reduced old columns independently reverified by old dual check (110 literal multipliers).
* Only 16 incremental reduced columns, versus 71 full generated columns; 16 active new moments, projected rank16, 512-bit packed basis estimate.
* Exact extension found, all 142 full literal multipliers independently checked, every old moment preserved.
* Certificate `range610_stage/g607_extend_k1.json`.

At k=2 the explicit 2^31-bit packed cap is exceeded: 39338 incremental columns versus 67179 full generated columns, 38758 active new moments, packed basis estimate 3026844768 bits. No rank or extension result at order2 is claimed. This is a resource stop under the declared cap, not a mathematical nonextension.

## 3. Direct local actual range consequence: finite order-11 certificate without full order-11 matrix

The range restoration should force the original first append bits to zero under the selected type and opposition conditions. The old stable Boolean atom IDs are

    x_470 = E(FirstAppendHi598(c),0),
    x_475 = E(FirstAppendLo598(c),0).

Both IDs and actual term keys were checked against the range610 manifest. Unit propagation on the literal actual CNF derives 118 signed unit facts, including +470 and +475. This uses the actual conditional type roots, opposition, bit definitions/range, and actual congruence/activation clauses; it is not an extrapolation from one satisfying assignment. To connect directly to G591 coefficient rank, `experiments/local607.py` reconstructs a flattened Macaulay column identity from the literal unit reasons.

For literal l write a_l for its falsity polynomial. Suppose actual clause c yields unit l, remaining literals j₁,...,j_m being known false by previous derived units −j_i. Then in the Boolean quotient

    a_l = f_c + Σ_i [ a_l · (∏_(r<i) a_(j_r)) · (1+a_(j_i)) ].

The factor 1+a_j is the previous derived unit's falsity polynomial a_(-j). This telescopes because f_c=a_l∏_i a_(j_i). Recursively replace each previous unit by its recorded original clause-multiplier identity, expand multipliers into squarefree monomials, and cancel identical pairs mod2. This produces an explicit sum of the original literal clause columns, not merely a sequence of short-degree polynomial-calculus steps. In particular the actual maximum union support of the flattened multipliers is calculated, not incorrectly identified with the maximum clause width. Independent verifier expands each named original column directly, computes maximum union order, and requires the final polynomial to be the target a_l exactly. Precharged flattening visit cap bounds work; no arbitrary proof-to-small-order theorem is claimed.

Actual result for the two range atoms:

| actual literal | flattened actual clause-multiplier terms | maximum union order | independently checked sum |
|---|---:|---:|---|
| +470 | 49 | 11 | 1+x_470 |
| +475 | 49 | 11 | 1+x_475 |

Total flattening multiplication visits 182. Certificate `range610_stage/g607_zero_consequences.json` contains exact clause IDs, multipliers and manifest/DIMACS digest. This proves both polynomial identities belong to the *actual full* order-11 G591 column span without enumerating the enormous full matrix. Every normalized range610 dual at order k≥11 must therefore satisfy

    λ(x_470)=λ(x_475)=1.

In contrast BOTH old combined597 G599 order1 and order2 dual certificates set λ(x_470)=λ(x_475)=0, checked from their exact support lists. Thus neither old dual can extend unchanged even on these old first-order moments to any normalized range610 order≥11 dual. In particular the successful same-order k=1 extension from §2 cannot extend to all orders while preserving its old moments. This is a precise obstruction to a tempting overly strong strategy of extending one arbitrary prior low-order dual forever. G591 asks for possibly different duals at each order/stage; the verified Boolean SAT assignment on this conditional new stage is compatible with these identities, so this result is **not** an obstruction to G591 itself or to stage SAT.

The order11 certificate is an upper order for the exhibited identity, not a proved minimum. No full order11 matrix/dual was constructed. The point of this direct geometry is to diagnose a restored actual range constraint with an exact old-moment correction requirement instead of inferring it from the old symbolic schedule's unsound unconstrained bit interpretation.

## 4. Endpoint status and blocker

The native helper formation/authentication and W_short↔original W_run proof-equivalence are still upstream prerequisites; the four restored native records are conditionally checked syntax/semantics, not yet authenticated actual PV defining/proved equations. This loop therefore supplies no new fully authenticated complete bad-type rank stage and no theorem deriving cofinal fixed-order duals from P≠NP. Stable projection testing and direct actual clause-derived moment identities now distinguish failure of a specific rank witness from failure of the endpoint-required existence claim. All new use is tied to the literal range restoration manifests; no additional synthetic rank examples were generated.
