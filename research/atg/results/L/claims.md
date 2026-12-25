# Claim records · v1 revision 1

Owner L. Review requests X for L1, L4, L5 and Z for L2, L3, L3a. Independent signoff pending on all records. No native machine or verifier changes. These records share the language, cost table, reproduction block and bibliography of [logic.md](logic.md), whose ID headings provide the proofs, quantifier definitions, internal implications and failure tests. U, B and I are theories in the specified expanded language. Write Sel for ∃R∈FP ∀e W₂(e,R(e)). The positive and negative directions refer to proofs of the sentence and its negation respectively.

## L1 · Witnessing

* Dependency M0 for the checker. Complete implication proposed for review. U ⊢ L₂ iff Sel. The negation is (U ⊢ L₂ ∧ ¬Sel) ∨ (U ⊬ L₂ ∧ Sel).
* The finite selector has the term list fixed before e. Standard invalid input has a constant answer. Compactness and first-success selection are proved in L1. Check the hull for function closure and quantifier-free agreement.
* Next decision for L2 is whether NoRef₂ holds. No reverse PV₁ implication from external correctness has been supplied.

## L2 · Independence in U and subtheories

* Dependencies L1 and open NR. For every specified sound theory T whose translated proofs are theorems of U, P ≠ NP and NoRef₂ imply T ⊬ L₂ and T ⊬ ¬L₂. Negation requires both assumptions and at least one such T proving either sign.
* Positive proof excluded by L1, negative proof excluded by standard truth. Check translated syntax in T. The remaining condition for the positive direction is defeating every FP selector on at least one valid code.

## L3 · Bounded induction

* Dependencies M0 and the U conventions of L1. Derivation for review. For every M ⊨ U and c in M satisfying C₂(c), M satisfies every standard bounded IND and PIND instance in the stated interpretation. A falsifier is one such M,c with a failing standard instance and parameters. For any Γ, failure of target conservativity would mean U+Γ+I ⊢ L₂ while U+Γ ⊬ L₂.
* Check canonical length zero, extraction of the exact prefix, dependent bounds and rank length. The E,D terms and endpoint predicate are fixed per formula, polynomial in joint parameters. Next check a separately encoded base-language sentence before transferring the result to it.

## L3a · Search axiom extension

* Dependencies L1 method and L3. Proposed complete equivalence for each Γ of true bounded total open search axioms as in L3a. Denote its quantified finite term condition by Q(Γ). A falsifier is ∃Γ [(U+Γ+I ⊢ L₂ ∧ ¬Q(Γ)) ∨ (U+Γ+I ⊬ L₂ ∧ Q(Γ))].
* The finite answer sequence must be consistent across repeats and cover every interpretation. The flattened universal implication uses that any such standard transcript extends to total functions. This addresses positive proofs. Standard truth still excludes negative proofs under separation. Check the quantifier order before replacing constants by growing query counts.
* Next test is the one-query strengthening L3b in [delta.md](delta.md).

## L4 · Common bound

* Dependency M0 for the equivalence, D1 only for the stronger conditional. B ⊢ L₂ iff PB. Negation is (B ⊢ L₂ ∧ ¬PB) ∨ (B ⊬ L₂ ∧ PB). Independence given D1 and NP ≠ coNP would fail if both hold and B proves either sign.
* Check that K retains all strings below permissible lengths and all earlier parameters. D1's index covers every legal reply. Positive proof excluded by ¬PB, negative proof by standard truth. Next decision is a construction for unbounded k. No such construction is assumed verified.

## L5 · Restricted transfer

* Dependency M0 for internal bridges and L2 for conditional nonprovability. For every fixed standard d≥2, U ⊢ L_d → L₂. Also U ⊢ Φ → L₂. Failure would require some such d with no proof or no proof for Φ. Semantic falsifiers would be a U-model with C₂(c) and one of those asserted lower bounds.
* The trace assertion and optional monotonicity assertion are universal, with a generator required only at d=2. Check the last emission, canonical size and exponent representation. Positive nonprovability follows from NoRef₂, negative nonprovability from P ≠ NP. No result for arbitrary syntax, gated targets or strong theories is claimed. Next decision is an internal trace equivalence in a specified weaker presentation.

## Shared cost accounting

| Resource | Unit | Worst case and source | Check by L |
|---|---|---|---|
| Program and state count | m bits, q states | m=q+1+36q(⌈log₂(q+2)⌉+12) on valid input | v1 |
| Formula and assignment | n bits | assignment length ≤n, pair length ≤3n+1 on successful verification | unary indices |
| Selector | m bits | fixed list and fixed polynomials, no input advice | L1 |
| Search axioms | calls | constant per term, answers polynomially bounded, oracle work excluded | L3a |
| Layout and preprocessing | bits | O(g²) unary circuit encoding for polynomial g | L3 |
| Storage and movement | transitions | native (n+2)², external trace O((n+2)²(m+(n+2)²)) bits | L5 |
| Search and verification | external steps | polynomial in m+n+length(y), fresh simulation per candidate | L1 |
| Whole procedure | time | polynomial per fixed term or fixed k, no native 2^s(n+t) claim | L1, L4 |
| Aggregate | list length r | at most r pair certificates of length ≤(maxᵢ mᵢ+2)^k, polynomial in length(X) for fixed generator and k | L4 |

## Reproduction and scope

From the repository root with CPython 3.12.3, assertions enabled, no external packages, run

    python3 atg/baseline/Track_A/checks.py > atg/results/L/actual.json
    python3 -c "import json; assert json.load(open('atg/results/L/actual.json')) == json.load(open('atg/baseline/Track_A/expected.json')); print('baseline OK')"

Observed `baseline OK`. No random inputs. This checks finite controls only. Each proof requires mathematical review using the cited locations in logic.md. No proof-assistant verification of the logic is claimed.
