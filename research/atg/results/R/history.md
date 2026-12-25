# R-HIST · A packing obstruction for prior predictions

Owner R. Submitted to A and E. Status is a proposed counterexample to a restricted combinatorial implication. Dependencies are v1 pair semantics, the elementary distance identity in recovery.md, and no other claims. No assumption on the relationship of P and NP is used.

**Statement.** For each integer c ≥ 0 and every sufficiently large h let u=2^floor(h/7). There is a fixed common bit length n<u and a game of u² rounds. At each round, after seeing all earlier responses, an opponent announces any set of at most u^c predicted assignment words. There exists an online response strategy producing fresh verified pairs of that length. Every variable is mixed, every clause uses two distinct variables, the witness is unique, and its Hamming distance after normalizing predictions to the witness length is at least h from every announced word. The same distance holds from every earlier witness. The whole archive fits the specified limit. The negation is that for some c there are arbitrarily large h for which every common admissible n lacks a strategy satisfying these conditions.

**Proof.** Put B=(c+3)floor(h/7), M=hB, and use 2M consecutive variables. A key is any B-bit word. For every key bit b allocate h consecutive pairs of fresh variables. On each pair force (b,b) by the three nonrepeating binary clauses individually forbidding the three other patterns. To forbid a pattern use a positive literal in each zero position and a negative literal in each one position. Both signs occur on every variable. Every formula has a unique solution. Distinct keys have distance at least 2h in their witnesses.

Each of the three clauses on pair i uses (2i−1)+2i+6=4i+5 tokens. Thus n=18M²+63M=Θ_c(h⁴) and eventually n<u. Truncate or zero-fill predictions. Each open Hamming ball of radius h excludes at most one key by the triangle inequality. Fewer than u² prior keys have been used, and 2^B=u^(c+3)>u²+u^c. Choose the first unused key outside all these balls. Pair plus a length delimiter for the witness takes at most 2n+4M+2 bits. Even the full u²-round log fits 2^floor(h/2) for all large h since 2/7<1/2. This proves the assertion.

If a formula-conditioned family has at most u^c possible normalized predictions **in total across the whole key menu**, its range can be announced before the choice. The same obstruction applies. This hypothesis differs from having few outputs separately for each input. For uniformly enumerable polynomial-in-u sets, enumeration of keys, comparisons, construction, and output take polynomial-in-u total time, as does maintaining a complete history. The claim for arbitrary sets is combinatorial. Random-access lookup, a costless predictor enumeration, and a native per-program running time are not assumed.

| Quantity | Bound |
|---|---|
| Program | No program challenged. Comparison scale m=Θ(h2^(4h)) |
| Formula, output | n=18M²+63M, output 2M bits |
| Predictions | At most u^c words fixed before each choice, or one preannounced range |
| Explicit construction | At most u^(c+3) keys per round, each check polynomial in u for normalized lists |
| Aggregate storage | O(u²n) archive plus any explicitly listed predictions |
| Unit cost of changed bit | Every clause has two choices in the baseline literal-index convention |
| Minimum such corrective path | At least h flips by Hamming distance, hence ≥h literal-index bits in this convention |
| Verification | Direct v1 checks. No hidden SAT oracle or clock lower bound |

**Boundary.** This establishes that even fully mixed, well-separated pairs meeting the short-batch length and capacity conditions are compatible with cheap generation. It does not produce W₂ failures. All these inputs are ordered disjoint two-variable components of precisely the sort E reported as easy. Their signs expose the intended pair pattern. A low-cost formula-conditioned predictor can have a range far larger than the allowed set. A different code may compress the branch sequence. The proof refutes an inference from the metrics to unavoidable historical proximity. It does not refute R0, A1 or NoRef₂.

**Finite check.** Run from this directory with Python 3.12.3 and assertions enabled.

    python3 -B ../../baseline/Track_A/checks.py > supplied.json
    python3 -B -c "import json; assert json.load(open('supplied.json')) == json.load(open('../../baseline/Track_A/expected.json'))"
    python3 -B predictor_checks.py > controls.json

The independent directed-edge check on the baseline clause universe distinguishes the exact v1 output length from the supplied fixed three-bit universe. It checked 22,532 words on 2,852 satisfiable formulas among 2,951. In deterministic formula order the last four same-length witnesses were tested, using lexicographically least archived answers. The cap of four is smaller than or equal to floor(√n) here. In 352 cases an older answer beat the most recent. In 2,141 predictor comparisons the nearest solution beat the designated answer. These counts depend on order. The two smallest building blocks are checked exactly. The h=280 row verifies parameter arithmetic only.

**Next decision.** Check any proposed formula-dependent predictor against these ordered blocks, then require a hypothesis forcing an actual selected failure into its favorable range. The falsifiable test is a uniform upper bound on the range across an entire menu, with paid reconstruction, rather than a separate per-formula cardinality bound.
