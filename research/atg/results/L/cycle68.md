# L68 · A single distinguished word for each length

Cycle 68, L. Proposed proofs for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [paper](../../Geometry_and_Independence.tex) §§1–3 and 118–122, [L1 and L3](logic.md), [PI-89](../../proofs/induction65.md), [Z64](../Z/cycle64.md). No change to ordinary v1. Use the uniform string theory U with every true universal open FP axiom. The native clock is inclusive and the output can be any satisfying assignment. The only separation considered in the proof of the second result is an explicitly hypothetical equality.

## L68a · Tally totalities

Let J consist of all standardly true sentences

    ∀m ∃h A(1^m,h)

where m denotes a unary size, A is a deterministic FP test and includes a polynomial bound on |h| in m+2. Formally quantify a string x and take m=|x|, with no access to x in A except via m. No universal quantifier over challenges occurs after h. This differs from the true guarded prefix scheme. The following are equivalent.

1. U+J proves L₂. One can also include full bounded induction in the original language.
2. There is a single such A and one deterministic FP map B such that for every m, every legal h for m and every m-bit table e, W₂(e,B(e,h)) holds.
3. There are deterministic FP functions F on unary lengths and R on codes with every F(1^m) satisfiable, such that for every valid m-bit e

       S₂(e,F(1^m)) ⇒ W₂(e,R(e)).

   Thus all codes on which a fixed uniform attempt fails must miss the **same** designated positive word at their length. R may refute on any word. There is no stipulated assignment generator for the designated word.

A mismatch of any two conditions would refute the theorem. Unlike the usual all-input search axiom, the length question here is independent of e. No strictness of these proof criteria is asserted.

**From a proof to common advice.** Bounded induction can be dropped by the countermodel argument in §2 or PI-89 with common premises. A proof uses only finitely many A_j. Add unary choice functions for them with just their universal answer guarantees. Every model with the totalities expands by choice on its unary elements. Require a default on malformed arguments. Compactness in this universal language, exactly the term-hull proof in L1, gives finitely many selector terms. If none worked on the input constant, the hull would still have all the choice values and would refute the proved sentence. Check each term's answer by W₂ and take the first passing it.

For any m all possible arguments to these finitely many terms' choice operations have length at most some fixed polynomial p(m+2), by structural induction using the legal output bounds. Use for h a rectangular array of one legal answer per j and unary length i from zero through p(m+2), with tags and polynomial padding. The verifier loops over polynomially many cells and checks the A_j. Each legal array extends to actual choice functions on all unary lengths by arbitrary valid choices elsewhere. Repeated queries to the same cell use the same answer. The compiled map B using only the array thus succeeds for **every** valid array on **every** m-bit input, simultaneously. There is no exponential enumeration of branches.

**From common advice to one word.** At m specialize the polynomial check of A to 1^m, allowing all candidate witnesses up to its bound by using a length field. Use the public compiler of §2. It outputs an ordinary v1 word F(1^m) of polynomial length, since g wires require O(g²) unary encoding and all unused required inputs may be mentioned by tautologies. Existence of some h makes it positive. Every actual verifying assignment decodes to a legal h. Simulate e within the native deadline on F(1^m), paying external time polynomial in m plus formula length, including table lookup and verification. On verified acceptance decode the emitted assignment and run B. On failure R is free to return a default. This proves the universal implication in condition 3.

**Back to the theory.** The universal implication in 3 is a true open guarantee in U. The single axiom asserting satisfiability of F(1^m) belongs to J since its assignments have length at most |F(1^m)|. In a model, given a valid e, take any such assignment. Either the program succeeds, so R gives a failure, or that very word and the supplied assignment witness failure. The empty conjunction gives y=0 on invalid inputs. This proof uses just one tally SAT axiom. Conversely 2 directly yields a proof by instantiating its A and the universal verifier guarantee. This reverse step relies on U. Standard truth of the implication need not entail a bare PV₁ proof.

The result lies between the ordinary FP criterion and the unrestricted polynomial window. A single successful FP selector gives 3 with a constant tautology. Condition 2 gives the window by size bounds. The reverse implications remain open. In particular, forcing a miss on every *unsuccessful* code does not require a word missed by all codes, and knowing that the distinguished word is positive does not give its assignment uniformly.

## L68b · An isolation condition under which these axioms add nothing

Assume E=NE, where E and NE use deterministic and nondeterministic time 2^O(s) on s-bit inputs. Restrict J to predicates with the following property. There is an FP family of tests I(1^m,j,h), for polynomially many indices j at each length, such that at every m some j cuts out a nonempty set of at most P(m+2) valid h for one fixed polynomial P. No bound on the other cells and no efficient choice of j is needed. This includes polynomially many legal witnesses by using one cell. Under the equality assumption, U already proves each such tally axiom. Consequently these restricted premises, even with bounded induction, leave the FP criterion unchanged. A counterexample would have E=NE and such a relation with no FP witness generator, or a mismatch of proof criteria.

Encode an answer h injectively as a fixed L=L(m) bit word with explicit length. For any small nonempty cell with k elements, let D be the product of their nonzero pairwise absolute differences, using D=1 when k=1. Then D≤2^(L k(k−1)/2). For s=2+L P(m+2)² some integer d≤2s makes the residues of that cell pairwise distinct. Otherwise each d divides D, so lcm(1,…,2s) divides D. The central binomial coefficient binom(2s,s) divides this lcm. Indeed each prime-power term in the factorial valuation difference is zero or one, with at most floor(log_p(2s)) terms. But binom(2s,s)=∏_{i=1}^s (s+i)/i ≥2^s>D, impossible.

Enumerate all j,d and residues r. For each output coordinate i ask whether some legal element of that cell with that residue has bit i equal to one. The query is the self-delimited binary tuple (m,j,d,r,i) of length O(log(m+2)), with fixed polynomial range checks. Its language is in NE by guessing the polynomial-length answer, testing it and the cell and reading its bit. Under E=NE this is deterministic polynomial time in m+2, uniformly over all tuples in range. In a singleton bucket the bit vector recovers the unique member. Elsewhere it may be meaningless. Test every assembled candidate and return a passing one. All loops and the output size are polynomial in m+2. The resulting universal postcondition is an axiom of U.

For one proof using several such predicates apply the argument to the individual premises before bundling. Products of polynomial ambiguity over polynomially many cells need not have polynomial ambiguity. Under E=NE, NoRef₂ together with a proof from J would force the designated words of L68a to defeat **every** such polynomial isolation family on infinitely many lengths. A finite number of exceptional lengths could be repaired by hardwiring one witness per exception. Neither E=NE nor an isolation family follows here from P ≠ NP.

## L68c · Logical audit

PI-89 passes for the specified named test. Compiler correctness and run agreement contain open tests on free inputs, and use [Buss conservation as stated in Krajíček, Theorem 12.1.3](https://karlin.mff.cuni.cz/~krajicek/sec-12-2.pdf#page=1) only on these universal consequences of the computation proof. Every represented satisfying assignment forces success of the perfect table, and its emitted assignment gives the reverse implication. Bounded formulas with earlier tests using the table as parameter are handled one fixed formula at a time. Opposite endpoints in bisection need no monotonicity. Thus bounded induction is available in the same model, preserving arbitrary common premises. The empty positive instance excludes invalid perfect codes.

Z64's independent unrolling counts the static table at lengths above its own size. The fixed circuit degree can exceed two. Under cofinal devices and Eval the bounded comprehension needed for covering and list witnesses follows via PI-68. In the Jeřábek relation a valid column forces a winning row to be valid, and every listed miss on a valid row has a valid column. Removing invalid entries is harmless. Internal validity supplies no universal guard asserting agreement with ambient search. In particular L68a does not grant tally witnesses parameterized by an entire internal table.

**Reproduction.** From atg run python3 -B verify.py --lean for inherited controls. This additional finite check of the residue step on sets of four-bit words printed 6884. It supplies no evidence about the equality assumption beyond testing the elementary sublemma.

```python
from itertools import combinations
trials = 0
for k in range(1,6):
    for v in combinations(range(16),k):
        s = 2+4*k*(k-1)//2
        assert any(len({x % d for x in v}) == k for d in range(1,2*s+1))
        trials += 1
print(trials)
```

**Next test.** Try to force condition 3 from a common horizon using properties of the unmodified v1 encoding. Alternatively, defeat 3 by constructing one table that solves the specified length word while resisting the actual FP attempt. An arbitrary assignment guessed by the prover is unavailable to the uniform attempt. All original independence goals remain unresolved.
