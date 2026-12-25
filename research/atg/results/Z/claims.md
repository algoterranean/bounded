# Z · Claim records, revision 1

Owner Z. Assigned reviewer L. Each entry incorporates its named section in [scope](scope.md) for the ordered formula, proofs and source locations. All records share the review checklist, commands and ledger below. No external oracle, planted input restriction or witness uniqueness assumption is used.

## Z1-H · Conditional engineered theorem

For each T ∈ {PA,ZFC}, Con(T) implies T proves neither H_M ∉ P nor its negation. Failure means a consistent such T and a proof of either side. No NoRef₂ or complexity assumption. This calibration uses the polynomial decision interpretation of v1 tables, an auxiliary counter program and the diagonal language defined in Z1-H. The index depends on T alone. The theory proves the hierarchy instance and both cases of the gate. Review the PR checker conventions and internal induction, especially the power inequality for arbitrary exponents. The result concerns only this language.

## Z1-V · Conditional engineered theorem

For each T above, Con(S), S=T+Δ, implies neither S nor T proves either side of ∀e ∃y W₂ᵍ(e,y). Failure requires Con(S) and an S-proof of one side. Dependencies are the Rosser construction for **S**, v1 semantics M0 and the Δ → L₂ decision bridge proved directly for S. The new verifier is a model change. The gate sees the formula length only. In the conditional construction the cutoff h precedes table construction. A run sees just F, and all records are charged to the code. Review the nonstandard tree induction and comparison with the standard verifier. No conclusion is drawn about the ordinary L₂ in T.

## L5-Z · Specified presentations of natural separations

For each Ψ of the bridge table, U proves Ψ → L₂. Failure requires a U-model of Ψ + ∃c C₂(c). M0 and the L3 maps for the TAUT variant suffice. These are first-order proof directions in U for explicitly coded sentences. Dependence of the generated machine on c is paid before its run. The circuit generator receives c and a length carrier s. No circuit may depend on the particular n-bit input. The nonprovability conclusions additionally require L1 and NoRef₂, or another source of nonprovability of L₂. Separate truth hypotheses are in the two-direction table. No identity of distinct arithmetizations is assumed.

## Z2 · Unresolved natural goal

For each listed T, the goals are Ind(T,L₂) and Ind(T,Δ) separately. A proof of either polarity refutes the respective goal. The universal witness argument stops at the lack of a target-specific extraction or countermodel. The exponential length example falsifies general FP extraction. The engineered gate supplies no missing premise. Continue only with the unchanged sentence.

## Common cost ledger

| Resource | Engineered cases | Natural bridge | Verification |
|---|---|---|---|
| Program and state count | First halt h gives q≤1+(2^h−1)(h+1), explicit v1 m(q) in scope. H needs only one bit per record. | Specialized table O(m+1) states, O((m+1)log(m+2)) bits for m=\|c\| | Z, symbolic |
| Formula and witness | n input bits, ℓ≤n, pair length 2n+1+ℓ | N includes every certificate field on input | Z, v1 |
| Advice and schedule | No guessed bits. One fixed index per theory. | No guesses, fixed parameter c | Z |
| Preprocessing | PR finite recursion in h, no polynomial bound in h assumed | FP in available inputs | Z |
| Movement and storage | One pass, stationary work heads, suffix cells in finite control | Marked scans with polynomial overhead | Z |
| Verification and reset | Gate ≤O((n+1)²) external unary simulation. Single run, no reset | Canonical trace verification FP in total supplied bits | Z |
| Whole procedure | Gated yes-run n+1+max(1,ℓ). H diagonal test 2^O(n+1). No recovery-message budget applies | Clock ≤(N+2)^(K(m+1)), actual run polynomial jointly in m,N | Z |
| Aggregate generation | One table only. No repetitions billed to an individual run | One description per c or c,s | Z |

## Commands and review

From the workspace root, with Python 3.12.3, assertions enabled, no packages or seeds, run

```sh
cd atg/baseline/Track_A
python3 checks.py > ../../results/Z/actual.json
python3 -c "import json; assert json.load(open('../../results/Z/actual.json')) == json.load(open('expected.json')); print('checks match')"
```

Observed `checks match`. [Actual JSON](actual.json) reproduces M0 and the other supplied finite controls. It does not test Rosser, independence or asymptotics.

* Verify identical B, checker and compiled index on both sides of each equivalence.
* Verify h excludes length h, preserves length zero and funds every output bit.
* Verify a table exists by internal recursion for all h.
* Check every positive proof obstruction separately from the negative one.
* Test L5-Z's initialization and trace graph in one specified PV₁ implementation. Absence of its internal proof limits transfer to that presentation.
