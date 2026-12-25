# G727 — exact switch-face coherent support across actual 81 → 85 source repair

**Scope.** Conditional finite source stages, not a proof of fixed quadratic PV₁ nonproof. G719 found four actual missing same-universe defining roots. Its verified old 81-root and fresh 85-root witnesses differ on 49 of 8,220 variables. The old singleton distribution cannot extend unchanged. We now construct and fully verify a genuinely non-singleton common support cell and its exact repaired restriction, rather than merely solve again.

## 1. Exact two-witness switch face

For the two actual checked assignments \(a,b\), put \(D=\{i:a_i\ne b_i\}\). Freeze all 8,171 coordinates outside \(D\) and write \(x_i=a_i\oplus u_i\) for \(i\in D\), so old and new endpoints have switches \(0^D,1^D\). This is an affine Boolean chart inside the actual ambient variable cube. A literal over a frozen coordinate is either identically true (drop its entire clause), or false (delete the literal). On a switch coordinate negate the literal exactly when \(a_i=1\). This gives the exact intersection of the old/new Boolean varieties with the chart, not a necessary-condition relaxation. Preserve the original clause IDs.

The actual new stage reduces to 571 nontrivial clauses: 522 binary, 45 ternary, and four newly added units. All old binary clauses have signs \((-u_i\vee u_j)\) because both switch endpoints satisfy the old stage. Build the directed implication graph only from these old binary clauses. Within each strongly connected component all switches are identical on every solution of the restricted old stage, by implications in both directions. Conversely enforcing one switch per component and then all restricted clauses imposes exactly the original restriction. Eight components, with sizes 15,15,14,1,1,1,1,1, account for the 49 variables.

Label the components \(s_1,\dots,s_8\) exactly as in the generated certificate. The old constraints remaining after removing tautologies and deduplicating are
\[
s_1\to s_4,\quad s_5\to s_6,\quad s_3\to s_7,
\]
\[
s_8\wedge s_1\to s_2,\quad
s_8\wedge s_2\to s_1,\quad s_1\wedge s_2\to s_8.
\]
Original IDs for the first three are 42743, 228549, 1000667, respectively. The last three come from 15 actual clauses each; the complete exact provenance lists are in the certificate. This is a literal quotient of the actual source CNF under the verified fixed face, not presumed independence of arbitrary relation atoms.

The three independent components of this final system are \((s_1,s_2,s_4,s_8)\), \((s_5,s_6)\), \((s_3,s_7)\). For the first, the triples \((s_1,s_2,s_8)\) are 000,001,010,100,111. The first three admit two choices for \(s_4\); the last two one. Hence the exact old support has \(8\cdot3\cdot3=72\) rows. Its indicator tensor is the external product of the three component indicator tensors (rank one across any grouping of the components, over any field); its normalized uniform probability tensor is their rational external product.

The 85-root stage adds exactly the four units \(s_1,s_5,s_2,s_3\) in actual clause order IDs 1001221–1001224 (original literals 1045,2830,8026,8165). These force all eight switches to 1. Thus the exact newer support in this same chart is the singleton \(b\); there is no other 85-root model in the chart. This does **not** say the unrestricted stage has a unique model.

## 2. Actual coherent support and repair

Take the uniform rational distribution on the 72 full old models obtained by expanding the eight switches. For any finite scope \(I\), its marginal is an actual rational distribution on assignments to that scope. Marginals agree under restriction at every order, supported on locally satisfying rows; taking supports instead of weights yields exact existential projection coherence. The four together new roots define an event of probability \(1/72\). Conditioning gives precisely the verified new singleton. The same reasoning works for each intermediate subset of the actual four roots because \(b\) remains in all these subsets. Old moment values are allowed to change: for example the new unit corresponding to \(s_5\) has old marginal probability 1/3 and fresh probability 1.

A strong extension principle that every old supported row survives, or that every singleton marginal can be preserved unchanged, is false for this source. Also within this fixed face no sequence of old-stage models changing fewer than 15 original bits per step can connect old endpoint to new endpoint: a size-15 implication component cannot be changed partially. This obstruction is explicitly face-relative; a path leaving the chart is not ruled out. The switch-level repair map sends every one of the 72 old rows to the all-one row. Its exact original Hamming cost histogram is in the certificate, ranging from 0 to49. No complexity lower bound is claimed.

## 3. General finite gluing principle and cofinal debt

For stable stages \(F\subset F'\) on the same variables and a nonnegative distribution supported on old models, if the new roots have positive joint mass, conditioning on them yields exact coherent new marginals. For an enlarged stable variable registry, let \(E\) be the subset of old supported rows admitting at least one full new extension. If \(E\) has positive probability, condition on it and choose any distribution on each nonempty extension fiber. Multiplying conditional row weights by fiber weights yields a new distribution supported on full new models with the conditioned old marginal. These assertions follow by finite sums; no unproved rank transport is used. Neither assertion guarantees positive joint mass or efficient fiber selection from SAT of local projections. With full support on all old models, positive mass is equivalent to satisfiability of the new stage, by restriction of a new witness; thus this unrestricted strategy by itself does not establish the needed cofinal theorem. A compact family retaining survivors through all genuine future authenticated roots under P≠NP is still missing.

Here the 72-row support family and the 1/72 intersection are constructed from actual complete witnesses and the exact extension clauses. This validates a specific nontrivial finite repair compatible with G719, not an acquisition procedure for arbitrary prefixes. No larger-stage witness was available in this loop. The source authentication marker remains conditional and no status was upgraded.

## 4. Reproducible verification

Run `python experiments/ground_stage/support727.py`. It binds both original DIMACS SHA256s and stable term/variable/record metadata, independently checks both original witnesses, restricts every old and new clause, computes the implication closure, enumerates all 256 quotient assignments, and verifies every original old clause simultaneously against every one of the 72 expanded old models via exact 72-bit truth masks. The new four-root intersection is also checked directly and contains exactly one row. The complete clause ancestry, component labels, support rows and Hamming histogram are in `experiments/ground_stage/g719_target85/g727_switch_face.json`.

Observed: 1,001,220 old clauses ×72 rows verified; four exact new roots; one survivor. Hashes old branch `e82b9d9193933c29d0afd727ef88f5f311998996e5f5516d3bb63c44b16486a2`, new SHA256 `943d3041fa9a4f278a361a5a787107dfbad506f75efc301b63040c0a5d523f34`. Conditional source provenance remains as before.
