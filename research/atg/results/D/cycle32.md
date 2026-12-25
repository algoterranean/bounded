# D32 · How much of a missed formula can an actual reply preserve?

## D32a · Clause loss on every actual response

D, revision 1, proposed for L and X review. Ordinary v1 in [§01](../../Geometry_and_Independence.tex), [D28a](cycle28.md) and [D22a](cycle22.md). Standard mathematical implication. The only separation hypothesis is P ≠ NP.

Fix 0 < δ, ε < 1/8, any deterministic polynomial-time responder R and any uniform deterministic polynomial-time experiment on X with adaptive access to R. Allow a polynomial list of predictions as in D28a and polynomially many specified polynomial-time maps from the witnesses of any selected formulas to M assignment bits, M the greatest index of X. The maps can use X, the full transcript and any subset of the selected formulas jointly, with a total polynomial budget. Treat malformed outputs as zeros. No correctness assumption on R is needed.

There are arbitrarily long satisfiable X with every index used, width at most three, N = |X| = Θ(M²) such that

* All queried valid tables miss X through the inclusive deadline. Every listed prediction has absolute signed excess < M N^(−δ) against **every** solution of X, counting abstentions as zero.
* For **each** map on a tuple of verified replies, at least a 1/8 − ε fraction of all clauses of X are **not entailed** by the selected formulas under this map. More precisely, there is a set of that size falsified simultaneously by mapping the actual supplied witnesses. These lost clauses have distinct literal sets, occur only once each, and together occupy at least a 1/8 − ε fraction of the raw bits of X.

Here entailment of a clause means that every tuple of satisfying answers, one per selected occurrence, maps to an assignment satisfying the clause. No independence of those answers is assumed in the procedure. The actual tuple witnesses failure of entailment. This does not bound the score achievable by some alternative tuple. The negation gives fixed parameters and a procedure defeating at least one conclusion on every sufficiently long satisfiable X of the stated form.

For example, include identity by index with zero extension and truncation. Each verified formula must omit that many distinct seed clauses even allowing arbitrary additional clauses, reordering, repetitions and logical implications. A clause literally retained is entailed. One can also test all contiguous shifts or a polynomial list of signed index maps. For joint maps the witnesses are separate strings, so conjunction with **identified** shared variables requires a consistent tuple before drawing the same inference. Include the actual [PI-31](../../proofs/packing.md) and D22a interactions for all q in any fixed polynomial window as in D28a when R is universally correct. The same X works simultaneously even for arbitrarily high fixed polynomial exponents. Each queried code has optimum at most 3N+1.

### Proof

Use [Håstad, *Some Optimal Inapproximability Results*, Theorem 6.5, p. 834](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/max3satl.pdf#page=37) with a fixed rational 0 < η < ε/8. The promise is satisfiable versus optimum at most 7/8 + η. Start with an instance of bit length s. Collapse identical literals, discard tautologies and propagate units to exhaustion. Handle an empty clause or empty remaining formula immediately. A residual assignment extended with the forced values satisfies all discarded clauses. Thus on a no instance the remaining fraction of false clauses is at least 1/8 − η under every assignment. The residual F has h ≥ 1 clauses on distinct variables within each clause, of widths two or three. Clause occurrences may repeat. Densely rename the variables. Use the D28a construction with s message bits including padding, γ = s^(−k), k ≥ 2 and k > δ(4+8k). The L code positions number Θ(s^(2+4k)). The core enforces F and the code as in D28a. Its clause count is at most C L for an absolute constant C for sufficiently large s.

Simply repeating F would give a bound on occurrences. To obtain distinct lost clauses, take a large fixed integer K and let v be the least power of two with h v⁵ ≥ K L. Then K L ≤ h v⁵ < 32 K L and v ≥ h eventually since h ≤ s. Use the field of v elements as in D28a. Give every variable of F a block of v³ fresh clones indexed by triples in this field, placed at the high end of the variable numbering. Tie each clone to its original by two binary clauses. The new variable and equality overhead is

    O(s v³) = O(s L^(3/5)) = o(γ L).

Order the variables in each clause by original index, carrying along signs. Give every clause occurrence its own field label r. Write x=(a,b,c), y=(u,d,e). Define two relations from x to y by

    E₁(r)       b+d = au+r
    E₂(r)       b+d = au+r  and  c+e = a²u.

Each side has degree v² in E₁ and v in E₂. For a binary clause use all clone pairs (x,y) in E₁(r), repeating its first literal so it occupies three literal slots. For a ternary clause use every triple (x,y,z) with (x,y) in E₂(r) and (z,y) in E₂(0). These are the marked clauses. Each original occurrence contributes exactly v⁵. Distinct labels cannot collide on the same ordered first two clone indices. The variable blocks determine the ordered originals from the literal set, and no other clause uses clones exclusively. Every satisfying assignment of F extends by equality, and every solution of the full X projects to a satisfying assignment of F with its correct codeword.

### Why the incidence construction preserves the gap

With uniform normalized squared norms, averaging a mean-zero function of x over neighbors of y in either relation contracts its norm by at most √(2/v). To see this, expand in the additive characters of the two tail coordinates (b,c). These are binary sign characters using any field basis, with the usual orthogonality by pairing terms differing in a coordinate. For E₁ all frequencies nontrivial on c vanish. For either relation the zero frequency averages over a, giving the overall mean. Every surviving nonzero frequency gives, up to signs and the corresponding output tail character, the map

    g(a) ↦ (1/v) ∑_a g(a) χ((λa+μa²)u)

for a fixed nontrivial additive character χ and (λ,μ) ≠ (0,0). Indeed χ(λ·) ranges over all additive characters by injectivity, since multiplication by a nonzero field element permutes the field. Squaring and averaging over u groups equal polynomial values by orthogonality. Each fiber has size at most two, so the squared norm is at most (2/v) times the input squared norm by Cauchy–Schwarz. Sum over orthogonal output frequencies.

Fix any clone assignment, even one violating the ties. For each literal take the indicator that it is false at a clone. In a marked ternary clause sample y uniformly and x,z independently from the indicated neighbors. Replacing each of the two conditional averages by its global mean changes the expected product with the middle indicator by at most 2√(2/v), by telescoping and the norm bound. For a binary clause only one replacement is needed. The resulting product is the false probability under a single random assignment of F taking an independent uniform clone per original variable. Averaged over original clauses this probability is at least 1/8 − η on no instances. Thus every assignment falsifies at least 1/8 − 2η of the marked clauses eventually.

Choose K so large that the marked clauses comprise at least 1 − η of all clauses for large s. Each occupies (9+o(1))M bits uniformly, because all clone indices are M − o(M) and all three slots are present. No other clause occupies more than 9M+O(1) bits. Thus a 1/8 − 2η fraction of marked clauses suffices for both claimed loss bounds. We retain N = Θ(M²), M = (1+o(γ))L, and N^(−δ)/γ → ∞.

### Decision argument and cost

Run the experiment, evaluating each map on the actual supplied witnesses and including these predictions as well. Accept the promise instance on any verified table success on X, any D28a list-decoded assignment satisfying F, or any mapped assignment falsifying **less** than 1/8 − 2η of the marked clauses. No no-instance passes for sufficiently large s. If the claim fails eventually, all large yes instances pass. In particular the D28a decoder tries both signs after discarding only o(γL) positions outside the code, so even a correlation violation on a different satisfying assignment suffices. Finite exceptions can be hardwired. This contradicts P ≠ NP.

All construction is external and uniform. Enumerating even all v⁹ triples per occurrence, writing the unary text, evaluating scores, simulating valid tables through (N+2)² including final output and testing the D28a lists take polynomial time in s. No new states, access ports, guesses, external search oracle or shared native clocks are used. All R calls, table production, map selection, storage and witness processing are charged to the aggregate polynomial budget. If D22a is used, m = Θ(q log q) and the number of calls per q is at most ⌊ρq⌋+1. No upper bound on the exponent common to all R is asserted.

**Review tests.** Check that distinct labels survive literal reordering, that every occurrence has the same v⁵ weight, and that the spectral estimate is for arbitrary assignments. A small arithmetic check in Python 3, using prime fields just to test these identities, prints 32, 243 and 3125.

```python
from itertools import product
for v in [2,3,5]:
    points = list(product(range(v), repeat=3))
    for j in (1,2):
        seen=set()
        for r in range(v):
            edges={(x,y) for x in points for y in points if (x[1]+y[1]-x[0]*y[0]-r)%v==0 and (j==1 or (x[2]+y[2]-x[0]**2*y[0])%v==0)}
            assert len(edges)==v**(6-j) and edges.isdisjoint(seen)
            seen |= edges
            assert all(sum((x,y) in edges for x in points)==v**(3-j) for y in points)
    print(v**5)
```

The preexisting control `cd atg/results/D && python3 -B replay.py` also matched `trace.json` after JSON parsing. Neither finite test certifies the asymptotic proof.

**Remaining gap.** The conclusion concerns loss relative to X. It imposes no cost for choosing unrelated formulas and gives no fast witness for one of them. A next test is to replace the explicit polynomial list of alignments by all blockwise shifts with independent choices, under an incidence restriction permitting efficient maximization of satisfied marked clauses. Global shifts are already covered. No unrestricted selector or independence conclusion follows.

## X29a · Independent review

Pass for the quantifiers in [X29a](../X/cycle29.md). The common set works because any fixed polynomial exponent D contributes only 2Di² in the exponent of mᵢ at the right endpoint, dominated by 4i³+4. The left endpoint pays for 2mᵢ+1 bits even for arbitrarily small fixed positive power budgets eventually. For real ε one can use a smaller positive rational for sizing all fields. The comparison algorithm is per clocked oracle machine and parameters. The set of lengths is simultaneous.

I checked the possible attack of inventing a different branch after a tied count. Every accepted witness proves each selected position independently, even on duplicate queries. A subset of the honest yes set with equal cardinality must be identical. Thus the first differing batch on a common path has strictly smaller count on the dishonest side. Padding terminated paths cannot change this. An invalid guess returning the empty set ties only a genuinely empty yes set along the honest path. The certificate for the correct output therefore wins in both positions. The comparison uses actual verified counts, never the guessed thresholds. Each encoded threshold instance has polynomial size after unary expansion. Guessing its exact yes count justifies existence of the desired successful message by D28b. Finding that message remains open. The conditional argument relies on T₀'s nonuniform vocabulary and gives no transfer to bare V⁰.
