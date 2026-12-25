# Z · Cycle 5 review and delta

## Independent review

**[L3c](../L/cycle5.md) passes.** At each fixed stage the feasible-value predicate uses only earlier choices. Bounded induction in that earlier language rules out an indefinitely improving path without a fixed point, even if the numerical value bound is exponentially large in its bit length. The interpretation by a term with parameter c follows from L3 after substituting lower symbols. The first invalid logged answer is identifiable by a deterministic lower-language computation precisely because the local test is open there. If no answer fails, all repeated queries agree and the standard finite table extends at that one stage. Later local choices can always be supplied. The implication with variable z is therefore shared universal before substituting nonstandard c. This works for computations with direct and nested calls as long as the fixed clocks and clipping conventions in the claim are retained. The finite tagged base causes no difficulty. No arbitrary final base call is eliminated by this reasoning.

**[L3d](../L/cycle5_global.md) passes.** In the specification theory a one-bit objective needs only an internal witness when the bit 1 is possible. The zero-bit-width and invalid inputs both admit the required defaults. In the full shared theory a fixed standard exponent suffices for the one-call proof, while failure of every exponent gives the bounded-absolute cut in the chosen expanded structure. In the exact axiom comparison, the improving-assignment certificate is available for every *standard* consistent bad table. Its totality transfers via Δ. Direct use of arbitrary standard totality in the specification-only countermodel would be invalid. A strict difference between the theories on L₂ is still unproved.

## New contribution

[Z5](cycle5.md) gives two equivalences for **all original-language sentences** at every fixed depth of global optimization. The specification adds no such consequences beyond U+I. Shared universal truth adds exactly the corresponding true bounded alternation level on top of U+I. The expansion in the proof selects canonical least optima only to build one model. No canonical tie rule is imposed on the shared axioms.

**Why the single-level flattening argument needs care.** Let C be a one-input circuit outputting constant zero. At level 2 let D on one input a output 1 iff a equals the single bit G₁(C). The partial table G₁(C)=0, G₂(D)=1 has consistent repeated queries and each answer separately occurs in a legal tower, yet no coherent tower realizes both. The higher optimum would have to be 0. This is a two-level counterexample to extension from *individual realizability* of answers. It does not refute L3c or L3d. The canonical expansion with explicit bounded defect tests avoids relying on such an extension.

**Next falsifiable lemma.** At level 2, does Spec₂ + Δ₂ entail every shared universal sentence **in the expanded language**, including sentences testing noncanonical tie choices? A countermodel needs a nonstandard legal choice tower satisfying induction and these original-language totalities, and a concrete shared axiom false there. Z5 only supplies one canonical expansion per original model. For this next test the later objectives can inspect earlier ties, so the original-language conservativity result cannot be used as a converse.

## Literature and scope

* [Li and Oliveira, §2.7, Lemmas 2.12–2.13 and Theorem 2.14, pp. 19–20](https://arxiv.org/pdf/2305.15235#page=19) give a universal extension with named truth predicates and least witnesses for bounded formulas. The theorem gives the direction from original proofs to the expanded theory. Z5 uses a different vocabulary with shared truth over arbitrary maximizers and full bounded induction. Its reverse direction is a separate same-domain expansion proof. No priority claim.
* [Buss, §4.1, pp. 17–18](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf#page=17) records the relation of induction and minimization in bounded arithmetic. The internal least-hit argument and history coding in Z5 use full bounded induction in the stipulated bit-string language.
* [Buss and Johnson, Theorem 6.1 and Corollary 6.2, pp. 31–32](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/NPSearch/NPSearch.pdf#page=31) compare Turing and many-one search reductions to named problems. This comparison alone gives no elimination of the last arbitrary call for W₂. L3c's model argument is separately needed.
* For the first-order completeness step see [L1's sources](../L/logic.md). All other steps in Z5 are direct arguments. Mathematical review is distinct from mechanization and finite testing.

## Z5 cost and reproduction record

| Resource | Bound | Checked by |
|---|---|---|
| Program, input and pair | v1 m=q+1+36q(⌈log₂(q+2)⌉+12), deadline (n+2)², successful pair length ≤3n+1 | M0 |
| Choice and schedule | Fixed r and machine codes before any inputs. Gⱼ answer length ≤ query length. No advice to the native machine. | Z |
| History and verification | A clock T≥input length+1 permits O(T²) bits of fixed-width configurations and records up to fixed encoding factors. Deterministic validation is polynomial in T. | Z |
| Quantifiers and aggregation | Each level adds polynomially bounded histories and a fixed number of bit comparisons. With fixed depth all bounds compose to a polynomial. No runtime bound for computing an optimum is used. | Z |
| Movement, reset and construction | External logic only, no native decoder or message budget. Fixed circuit maps unroll polynomially many time layers. | Z |

From the repository root run the following with assertions enabled.

    python3 -B -c "import json,subprocess,sys; p='atg/baseline/Track_A/'; assert json.loads(subprocess.check_output([sys.executable,'-B',p+'checks.py']))==json.load(open(p+'expected.json')); print('baseline OK')"

Observed `baseline OK`. This tests the unchanged finite v1 fixtures only. For independent proof review check history existence with nonstandard clocks, the Σⱼ definition of a wrong canonical answer at a tie, universal validity of the lower-expression compiler identities, the guards on empty bounded ranges and the distinction between one expansion and all expansions.
