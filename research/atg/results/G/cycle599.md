# G599 — Fixed-order ground CNF coefficient-rank certificate interface

Cycle599 implements G591 against E597's actual CNF manifest format. This is an executable proof-specific diagnostic, not a proof of the all-order cofinal G* rank theorem. We do not treat a finite rank result, still less a toy instance, as progress toward the quantified endpoint absent genuine complete-stage coverage.

## 1. Scope and binding

`experiments/macaulay599.py` reads E597 `pv-ground-cnf-v1` stage JSON and matching DIMACS. It checks contiguous variable and clause IDs, variable kind/key, exact ordered signed clause lists against DIMACS, and presence of clause provenance kinds. Each output certificate is bound to SHA256 of both raw immutable files, plus recorded upstream manifest hash. All reported original clause IDs refer to exactly those files. This is **syntactic integrity**, not an authentication of human PV axiom provenance or completeness of the theory. E597/Z601/L596 perform separate schema and literal substitution checks; actual W compiler and cofinal universal basis remain separate.

## 2. Exact matrix and independent checker

For order k, clauses with support r≤k contribute columns x^S f_c for |S∪vars(c)|≤k in the squarefree Boolean quotient F2[x]/(x_i²−x_i). If a multiplier includes an internal variable occurring positively in c, the column vanishes because x_i(1+x_i)=0; an internal negatively occurring variable multiplies x_i into x_i²=x_i so repeats the base column. An actual tautological clause has f_c=0. Thus the producer generates all external multipliers S disjoint from vars(c) of size≤k−r; they span exactly the full specified G591 matrix, even when internal duplicates/zeros are omitted from elimination. Clauses whose support exceeds k have no columns at that order and are explicitly counted, **not** permanently dropped from the complete stage.

The producer expands actual literal factors, discovers exact active monomial rows (plus the constant; all other ambient rows are zero), then represents each column by a Python integer bitset. Highest-pivot column Gaussian elimination tracks a bit-packed XOR provenance of original (clause ID,multiplier) pairs. If pivot 0 is reached, the corresponding column equals 1 and the certificate lists a sum of literal original columns yielding 1. Otherwise normalize a dual with constant value 1 and all nonpivot coordinates except the constant set to zero. In ascending pivot order choose each pivot coordinate to annihilate its pivot column; each constraint uses only lower coordinates and itself. This yields an exact linear functional annihilating every generated column and therefore the full specified matrix.

The verify mode independently expands a literal clause as x_N Σ_(A⊆P)x_A, where N/P are negative/positive variable sets (tautology zero); internal multiplier overlap is handled directly. For a dual it enumerates **all** eligible multipliers, including internal zero/duplicate ones, and independently verifies normalization plus λ(x^S f_c)=0. For a span certificate it checks each named actual clause/multiplier scope and explicitly XOR-sums the independently expanded terms, requiring precisely {constant}. It does not merely rerun the Gaussian solver. Verified dual certifies exact rank increase by one upon adjoining constant; it does not independently certify the numerical rank metadata, which is a solver diagnostic. The span certificate certifies the opposite. A constant-in-span certificate is a sound Boolean refutation of that explicit full stage, even at a low degree; actual bare-PV proof meaning still depends on genuine authenticated PV and bad-type provenance. A dual at order k is not a proof of SAT unless all Boolean monomials/clauses of the full stage can be handled at sufficient order; in particular low-order ignored clauses may be contradictory.

## 3. Explicit costs, no hidden full ambient enumeration

Let n variables, q clauses, full ambient basis P=Σ_(j≤min(n,k))binom(n,j). For each r≤k clause, raw literal multiplier count is 2^r Σ_(j≤k−r)binom(n−r,j), and generated count is the same sum without 2^r (zero tautologies excluded). The producer first discovers the actually occurring monomial rows by one pass over the reduced generated columns; discovering active rows plus the constant costs at most the generated column count times 2^k expansion terms. It does not enumerate the entire size-P ambient space when many rows are identically zero. R=number of active monomial rows, C=generated columns. A Gaussian basis has at most min(R,C) elements, with worst-case raw bit capacity ≤min(R,C)(R+C) for the column and provenance vectors; actual Python metadata, dictionary/set, origin lists and integer object overhead are additional, charged finite data. Elimination uses at most min(R,C) XORs per generated column; each XOR processes at most R+C bits of packed representations. Independent checking charges the raw multiplier count times at most 2^k expansion terms plus monomial operations on n-bit masks. These are explicit polynomial costs in actual stage size at each fixed k, not a uniform polynomial bound for growing k.

CLI caps on active rows, generated columns, packed basis bits, maximum expansion, total term visits, and independent full verification columns fail closed rather than silently dropping constraints. Default caps are 150000 active monomials, 1000000 generated columns, 2^30 worst-case packed basis bits, 2^16 terms per expansion, 16000000 term visits, 4000000 full verification columns. Caps can be predeclared larger for a given stage; cap failure is a resource limit, **not** a rank obstruction.

Example command structure (using actual E597 artifacts):

    python experiments/macaulay599.py solve --manifest stage.json --dimacs stage.cnf --k 2 --output cert.json
    python experiments/macaulay599.py verify --manifest stage.json --dimacs stage.cnf --k 2 --certificate cert.json

The relevant direct research target remains: for each fixed k, arbitrarily late **complete actual bad-type** stages admit a checked dual. Even successful finite runs cannot establish that all-order/cofinal property or derive it from P≠NP. A source-authenticated arithmetic-only substage is a pipeline validation, not evidence for the actual W exclusions.

## 4. Executed reviewed-only arithmetic stage

E597 `experiments/ground_stage/arithmetic597_stage/stage.json` and `stage.cnf`: externally reviewed L596 actual Jeřábek base-schema substitutions, 25 actual named terms, 340 Boolean variables, 7020 exact clauses (reflexivity, congruence, transitivity, gates and arithmetic roots). This has **no Wrun/Valid bad-type roots**; it validates the rank interface on authentic ground arithmetic, not the actual full negative type. Certificate files are retained beside the stage.

| order | ambient monomials | active rows | generated columns | independently checked literal multipliers | rank → augmented rank | order-ineligible clauses |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 341 | 40 | 39 | 78 | 39 → 40 | 6981 |
| 2 | 57971 | 12840 | 13291 | 26644 | 12541 → 12542 | 6950 |

Both normalized duals independently verified. For k=2 the packed worst-case basis/provenance estimate was 335522040 bits (below 2^30), Gaussian XOR count 2238. Order k=3 declined under predeclared caps: 6550951 ambient monomials, 2265056 generated columns and 4592758 raw literal multipliers, exceeding 1000000 generated-column cap (also other conservative caps). No k=3 rank or obstruction is claimed. This is exactly the intended fail-closed behavior.

## 5. Executed conditional W-linked combined stage

E597 `experiments/ground_stage/combined597_stage/stage.json`, `stage.cnf`, stable arithmetic prefix retained, 30 terms, 505 variables, 12371 clauses. Authentication label is explicitly **conditional**: eleven native records include D600 eight proposed native semantic lemmas, empty exclusion, R598 Valid(c) and c-dependent Wrun exclusion. They are linked to the original checked semantics at the intended interface, but lack complete machine-authenticated universal PV derivation/definitional compiler; the full native598 expansion is not claimed processed. The ranked input retains every clause of this exact emitted combined stage, including its actual type roots (at degree where supported).

| order | ambient monomials | active rows | generated columns | independently checked literal multipliers | rank → augmented rank | order-ineligible clauses |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 506 | 56 | 55 | 110 | 55 → 56 | 12316 |
| 2 | 127766 | 26772 | 27841 | 55814 | 26330 → 26331 | 12250 |

Both duals independently verified. The initial k=2 run stopped at its default packed estimate cap (1462099236 vs 1073741824 bits); a separately predeclared rerun at 2147483648 bits, with unchanged other caps, completed (4611 Gaussian XORs). This is an explicit finite computational budget change, not a source/native clock change. k=3 was declined at 21465026 ambient monomials, 7044852 generated and 14229630 raw multiplier columns; no k=3 rank claimed. Certificate files `g599_k1.json` and `g599_k2.json` are retained beside the combined stage and hashes. Root's independently verified full SAT assignment for this conditional Boolean instance goes beyond the degree-truncated dual here, but still cannot authenticate the conditional native formulas or establish all-stage SAT.

**Endpoint status:** executable G591 rank/independent certificate verification on actual emitted arithmetic and conditional linked stage artifacts is achieved. The complete authentic native compiler/provable axiom enumeration is still missing; the conditional manifest is not a fully authenticated actual C_N of PI203. Even a fully authenticated finite SAT stage would not prove G*. No theorem deriving cofinally many fixed-order duals from P≠NP has been supplied.
