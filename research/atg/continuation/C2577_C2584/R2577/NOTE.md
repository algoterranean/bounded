# R2577 — actual internally indexed signed-AND extension valuation in every model of PA

## Scope and new proof

For arbitrary arithmetic structure (A) satisfying the literal historical PA theory, let four *given* beta-coded descriptor tables encode the two input indices and their signs for each of (K) extension rows, where both (K) and base belong to (A), not necessarily the standard cut. Row (i<K) adds index (base+i+1), with both inputs at most (base+i) and each sign 0 or 1. These are exactly the signed-AND extension gate conditions of the original D2538/R2545 EF format, once the original record stream is decoded and its extension records placed into the descriptor tables.

Given any existing beta-coded assignment to all indices ≤ base, there are beta codes (a,c) for an extended assignment that preserves every old value and, for each internally indexed extension row, satisfies

    β(a,c,base+i+1) = [β(a,c,L_i)=s_i AND β(a,c,R_i)=t_i].

If the old entries are Boolean, all entries through (base+K) are Boolean. The completed assignment is **unique on the relevant indices**, though the pair of beta codes need not be unique.

Lean: `gate_valuation_completion`, `gate_hist_boolean`, `gate_valuation_unique`. Six audited declarations pass the actual pinned Lean kernel, all use only ordinary Lean axioms `propext, Classical.choice, Quot.sound`; no `sorryAx`. There are 12 theorem declarations in the module.

### Why the nonstandard length is legitimate

This is not an external induction over natural numbers or a postulated history object. `rowD` is an explicit arithmetic DFormula with seven bound intermediates for the four descriptor values, two earlier assignment values and one new value. `rowD_eval` proves the literal arithmetic semantics. `prefixD` guards (k≤K), existentially quantifies beta codes, and requires preservation through base and gate correctness for all (i<k). Its exact semantics are checked in `prefixD_eval`. The prior L2525 `expanded_beta` theorem supplies beta append in arbitrary actual PA, using literal arithmetic hypotheses and PA-derived CRT. Step (k→k+1) chooses a Boolean gate result, appends at base+k, preserves all previous gate checks because every earlier input and output lies in the preserved prefix, and proves the new row. The already proved actual PA induction `expanded_induction` then applies to the explicit `prefixD` at (K). A second explicit equality-prefix induction gives uniqueness of the completed valuation. Boolean soundness follows directly by partitioning indices into old and new positions.

## Connection and limitations

This closes the genuinely internally indexed existence/uniqueness of extension valuations needed before proving EF line soundness in an arbitrary PA model, in contrast with R2569's external kernel proof of actual EF checker soundness. No separate recursive-history existence premise is assumed. It is not a whole object-PA EF soundness theorem: the exact byte-checker-to-beta-descriptor transport is still needed, as are actual internal formula-arena valuation, line-rule satisfaction induction, and proof of the final negated-CNF correctness in the historical PA object syntax. Initial assignment and all four descriptor beta tables are explicit inputs. The beta append method establishes existence in PA and can have enormous representation lengths; no S₂¹, PV₁, or paid polynomial-cap completeness follows. No unrestricted EF proof supply, Oliveira 5.15, or P-vs-NP independence follows.

## Reproduction

Pinned Lean 4.26.0 and prior actual PA modules L2517/L2525 (replayed in C2569_C2576/L2573, see its replay-prior.sh) required. Run `./replay.sh` from this directory after archive/Mathlib restoration. The ordinary control script extracts actual extension records from R2561's tiny literal EF proof and D2538's full affine EF fixture, then constructs concrete CRT beta tables and checks old preservation / every actual gate; these are executable sanity checks, not proof of byte-to-object transport.

Controls PASS: tiny actual 1-extension proof (base 1), 28 checks; full stored affine proof (base 50, 340 actual extensions), 2,924 checks. Total 2,952.
