# Z81 · Full-clock windows, short advice and a tractable range for unary premises

Z, Cycle 81. Independent review for PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [PI-104](../../proofs/windows80.md), [PI-105](../../proofs/advice80.md), [L78c](../L/cycle78.md), [PI-103](../../proofs/density79.md) and [PI-93](../../proofs/selection70.md). Retain marked program length m=|e|, binary k≥1, M=m+|k|+2 and b_j=M^((k+2)^j) for each standard j≥1. All clocks count the inclusive last update. All comparison claims concern positive proof existence, with no complexity separation assumed. Write T for bare PV₁. Use U, K and D as in PI-103, J as in [PI-99](../../proofs/catalogue75.md). All extra unary assertions are selected by external truth.

## Z81a · Independent audit of PI-104 and PI-105

The stated comparisons pass. For any fixed open PV guard R(m,k) on sizes, with m provided in unary by length extraction and k in binary, both the full-clock sentence L* and its finite windows H_j can additionally be restricted to sizes with R. Under this restriction the same comparisons hold with the corresponding restricted printer requirements. A falsifier needs a mismatch for one of the stated bases, premises and resource tests.

**Window.** A model failing the largest of finitely many H_j has e,k with R and a buffer of length ≥b_(j+1). It cannot have a missed good pair of length ≤b_j. Compute earlier bounds by the capped scan. For pair length ≤b_j the formula length n obeys

    (n+2)^k ≤ (M b_j)^k ≤ b_(j+1)

by k≤2(k+2)^j. Thus a clock from any larger buffer can be truncated, with identical success at the exact length. This establishes simultaneous failure of all earlier windows. Compactness gives one model with common e,k failing all standard windows. Retain the union of the length segments bounded by b_j. Powers of the bit lengths required by fixed PV operations are absorbed by finitely many further segments, and bounded formulas agree with the ambient structure. All universal closures of bounded formulas persist. The same e,k satisfy R. Every retained good pair has its successful exact clock in the next segment. Conversely full success at e,k supplies all the b_j by repeated positive tautologies, truncation and multiplication. A proved window therefore suffices. No appeal to total exponentiation or standardness of e,k is permitted. For the finite additional ∃u∀v bounded premises, include u in the initial width and condition on the entire ∀v premise as in PI-104. Unconditional witnessing is not claimed for this variant.

**From proofs.** On H_i inputs (e,k,z) use a fixed default off the active guard and an open test on the active guard. For U, universal term extraction applies directly. For D, use a polynomial cut in the total input size **including z**. If no rectangle bound sufficed for the finitely many used premises, projection and compactness would supply one bad input with legal rectangles through all standard powers. Every retained input length in that cut is then served by a retained passing cell. This contradicts H_i. Moving the challenges across the implication gives a disjunction of an actual output and a specific failed check. Universal term witnessing on well-shaped rectangles supplies that correction. Independently sampling polynomial stacks at inverse-polynomial density and discarding only an exposed bad entry yields success ≥2/3 by the PI-103 union bound, regardless of adaptive choices. Generating z with b_(i+1) bits costs polynomial time in that size. The analogous K proof already forces the output bound by standard truth.

**Back to proofs.** For a printer of worst-case cost polynomial in b_i increase j to absorb its output and all costs. Supply z by the H_j input. Cap simulations, verify the actual answer and clock, and use defaults on inactive inputs. Deterministic correctness now belongs to U. For randomized success, at tuple length s amplify with 2s+4 independent blocks shared across inputs. The global bad fraction is at most 2^s 3^(−2s−4), so one D axiom on polynomial seed length suffices. For K use a rectangle indexed through s covering every smaller required advice index, with bounded universal challenge on the marked tuple. A passing seed or rectangle gives H_j by projection, including the default for malformed encodings. In both methods the single axiom demands syntactic success of a guarded computation checked by an open test on an arbitrary tuple. It does not require the model to prove a probability estimate. U is recoverable from K or D by dummy replies and an explicit universal challenge. All true universal closures of bounded formulas already include a true H_j in its bounded form, with the inactive default and the active output length bounded by |z|. For the remaining standard pair-bound-to-advice implication see Z81b.

## Z81b · Quantitative refinement of the advice bound

Suppose all valid e,k under the guard have some missed marked pair through b_i for one standard i. There is a deterministic printer using time polynomial in s=b_(i+2) and **O(s^(1/9)) bits of advice indexed only by s**. At one specific (m,k) its record uses O(b_i) bits and needs at most one potentially long pair. A counterexample would require the pair bound but no such printer. The extra two levels are part of the time statement. This estimate alone gives no lower bound on required advice.

Use the smaller tournament of PI-93 and [A69b](../A/cycle69.md), here with the variable clock. For each valid column v compile X_v asking for a marked missed pair through b_i. A length field permits shorter answers. The guard permits verification in time polynomial in b_(i+1), including the full native run. Unary Tseitin encoding, area and padding make every X_v of length ≤N=b_(i+1)^C for a fixed C. Solutions project to actual misses, and actual misses extend by deterministic gate evaluation. Each X_v is positive by hypothesis. Take the same m-bit tables as rows. Row u serves v when u solves X_v by its own native deadline. This relation is computable in time polynomial in s, since (N+2)^k≤b_(i+1)^((C+1)k)≤s^(C+1).

Greedily cover half the remaining columns with one row while possible. Either ≤m+1 rows cover all, or a list of m+1 columns hits a miss of every row by a union bound on independent samples of the residue. In the former case store the rows and project a solution on X_e. In the latter, attach one serving row to each listed column if possible. Their solutions witness positivity and e misses at least one. Otherwise store one entirely unserved v and one missed pair for v of length ≤b_i. Its forward gate assignment witnesses X_v, missed by every row. The code cost is O((m+1)²+b_i)=O(b_i). Empty and invalid lengths need only defaults.

For fixed s,k there is at most one m with b_(i+2)=s. Also k≤log₂ s, and the record's b_i equals s^(1/(k+2)²). The k=1 term is s^(1/9). The remaining records together use O((log s)s^(1/16)) bits, including indices and length tags. Sequential reading and projection are polynomial in s. This jointly accounts for all collisions without rectangular inflation of the actual advice. PI-105's polynomial padding inside its unary K assertion remains valid.

## Z81c · When one true unary NP relation already suffices

Fix a PV-open predicate R(m,k) on sizes satisfying for some standard r≥1

    R(m,k) and k≥1 imply 2^m ≤ b_r in the standard integers.

Then the following are equivalent for L* restricted to R.

1. For some standard i, every valid e,k in R has a marked missed pair through b_i.
2. T plus **one** standardly true unary NP totality in J proves the restricted sentence.
3. T+K proves it. Equivalently, all true universal closures of bounded formulas suffice.

A mismatch would falsify the result. This applies, for example, to m≤(k+2)^r. The side condition is external. A proof of the growth implication in T is unnecessary because a polynomial check of eligibility is included in the J relation.

**Proof.** The implications 2⇒3⇒1 follow by inclusion and Z81a. From 1 fix j≥max(i+1,r). At unary size s, scan every 0≤m≤s and 1≤k≤s. Retain a cell if R(m,k) and b_j≤s according to capped arithmetic. Check for every retained cell that 2^m≤s. Fail the whole check if this is false. In a retained cell enumerate all m-bit programs in ordinary number coding and check for each valid one an actual missed pair of length ≤b_i, verifying the entire deadline by truncating the s-bit buffer. Invalid codes use the fixed default. Implement those loops by at most s program slots per cell with ordinary length guards. In particular there is no exponential loop on inputs failing the eligibility check. Use polynomial rectangles with tags and at most s payload bits per entry. The single relation requires the rectangle to pass this deterministic computation. Its totality is true by 1 and the size hypothesis. It is a J axiom.

Universal projection and test guarantees are provable in T by the same scan invariants as PI-99. Explicitly, a passing running conjunction through a prefix implies every cell tested in that prefix passes. At a retained pair of indices with 2^m≤s, the numeric code of each marked program is less than s, and its own slot is scanned. The address computations use only the prescribed fixed rectangular dimensions. Compare a free nominated slot with the scan by length induction on the loop in S¹₂(PV) and descend only unconditional universal implications as in [L65a](../L/cycle65.md). No predicate of external truth occurs inside these computations.

In any countermodel with R and a full solver e,k, take a represented s≥b_j,m,k. This is possible by the tautology construction in Z81a, or by its b_j buffer together with the full clock on the empty conjunction giving length 2^k≥k. The J axiom supplies a passing rectangle. Its own checks now give 2^m≤s internally, even if the side condition lacked a T proof. Projection supplies an actual miss at the true deadline. This contradicts full success, proving 2.

**Consequence for the original quantifiers.** Suppose T+K proves unrestricted L*. In every T+J model with an unrestricted full solver e,k, its program must have

    |e| > (k+2)^r for every standard r≥1.

Indeed apply the restricted result for each fixed r externally. More sharply 2^|e| exceeds every b_r in the sense of the corresponding capped comparison. To formalize this last guard, decide b_r≥2^m by binary power scans saturating at 2^m on an explicit m-bit length parameter. Use the unary length representation 1^m, computed from e and in the J scan from s. Thus any remaining nonuniform obstruction for T+J under this hypothesis lies in the large-program range. Every fixed k still admits arbitrarily large m outside all individually fixed slices. This does not solve L₂.

### Comparison and reproduction

The closest prior ingredients are PI-81's fixed-clock coverage, PI-93's three certificates, and L78's unary tests. The new range calculation uses the number of programs at a given size in a single unary totality, independently of an untrusted selector. Polynomial padding alone could shrink an advice exponent by moving to a larger index. Z81b fixes the index b_(i+2) in advance. No claim of literature priority or of actual proof existence is made.

Run python3 -B verify.py --lean from atg for inherited checks. This Python 3 control tests the arithmetic only. Expected Z81 196.

```python
from collections import defaultdict
p=defaultdict(list)
for i in (1,2):
    for m in range(14):
        for k in range(1,8):
            M=m+k.bit_length()+2
            B=M**((k+2)**i)
            S=B**((k+2)**2)
            assert B**9<=S and (B+2)**k<=B**(k+2)
            p[S].append((i,m,k,B))
            if 2**m<=B: assert m<S.bit_length() and 2**m<=S
assert all(sum(B for i,m,k,B in a if i==j)**9 <= 16**9*s for j in (1,2) for s,a in p.items())
print("Z81",sum(map(len,p.values())))
```

Next test whether a polynomial-size subset of the programs can replace exhaustive scanning in the J rectangle while still supplying every needed witness. A mere covering promise with unverifiable column coverage is not a J premise.
