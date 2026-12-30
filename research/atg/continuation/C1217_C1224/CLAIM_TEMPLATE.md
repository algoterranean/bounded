# Claim ID and revision

- Owner and independent reviewer
- Model and any deviations from version 1
- Status and dependency IDs
- Exact theorem with ordered quantifiers
- Exact negation and what would falsify this result
- Theory, language, standard assumptions and internal proofs needed
- Who knows each parameter, when and at what cost
- Proof or explicit counterexample
- Source with page or theorem number for each imported step
- Reproduction commands, environment and expected output
- Surviving statement and open obligations
- Next decision and dependency affected

## Cost accounting

| Resource | Measured in | Worst-case bound | Uniform reconstruction or source | Checked by |
|---|---|---|---|---|
| Program and state count | m, q | | | |
| Formula and witness | n, output bits | | | |
| Advice, schedule, selector | guessed bits s | | | |
| Layout and preprocessing | steps | | | |
| Storage and movement | cells, transitions | | | |
| Search, reset, verification | steps | | | |
| Whole procedure | t and 2^s(n+t) | | | |
| Aggregate generation | rounds and total time in m | | | |

## Review outcomes

State whether this proves a special case, a conditional theorem, a finite check, a failed route, or a complete implication. For independence give a separate proof or explicit gap for each direction. Flag whether a result is about an engineered statement.
