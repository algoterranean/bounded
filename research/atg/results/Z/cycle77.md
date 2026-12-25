# Z77 · A uniform finite schedule for the early-clock consequence

Cycle 77. Z reviewing PI-101, proposed strengthening for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [PI-97–98](../../proofs/prefix74.md), [Z75](cycle75.md). Ordinary v1 with arbitrary verifying assignments. Learly uses a binary variable exponent k, unrestricted good pairs and a successful prefix of length ≤(n+2)^k. This argument is external. No cryptographic or separation premise is used.

## Z77a · PI-101 passes with a common depth and no clock constructibility requirement

Let B consist of U, all true universal closures of bounded PV formulas and full bounded induction in the PV language. If B proves Learly, then there are fixed standard J≥2 and m₀ such that **for every m≥m₀ and every integer schedule**

    b₀=m,    b_(r+1)≥(b_r+2)² for r<J,    b_J≤2^(2^m),

there is a satisfiable ordinary v1 word F of length n in [m,b_(J−1)] with the following property. For the least r with n≤b_r, **no valid table of description length ≤floor(log₂ b_(r+1)) succeeds on F by b_(r+1) updates**. Both the table and the chosen answer may depend on F. The same conclusion follows from a T₂(PV) proof by inclusion. Negation requires such a proof and, for every J and threshold, a schedule beyond that threshold on which every positive in the interval has some such successful table.

In particular take b_r=g^r(m). For any nondecreasing g≥(x+2)² with log₂(g^j(m))=o(m) for every fixed j, the last condition holds eventually and g(n)≤b_(r+1). This proves the proposed implication with **one J independent of g**. The starting threshold for the g corollary may depend on g. No algorithm for computing g is needed. The much weaker last condition g^J(m)≤2^(2^m) suffices at the m in question.

### Unary generators may use different small indices

Suppose that no uniform J,m₀ exist. Take a schedule of depth j for each j≥2 with m=m_j→∞, easy throughout the stated range, writing b_r for its r-th entry. Take a nonprincipal ultrafilter on j. In the ultrapower of the standard FP structure retain every class with the following representation. For some fixed r and fixed deterministic procedure P, eventually a representative at j is the output of P on **some** unary input of size s_j≤b_r in time ≤b_r. The indices need not be computable from j, and different elements can use different sequences. A partial P is allowed. Ignore finitely many indices j≤r and use arbitrary defaults on exceptional indices.

Any fixed tuple of such unary sizes bounded by b_r can be supplied as a single unary size bounded by a fixed polynomial in b_r+2. Use iterated Cantor pairing and decode by polynomial scans. The simulation times and tuple overhead fit b_(r+c) for fixed c since each step at least squares. The hull therefore contains constants and unary m, and is closed under FP. Moreover for each fixed r one can supply the integer

    d_r = ceil(log₂ b_r)

as an extra unary index, since d_r≤b_r. The generated string of length 2^d_r costs polynomial time in b_r and supplies an upper bound less than 2b_r for every relevant cutoff. No index of a growing number of stages needs to be retained jointly. No upper bound in the original m alone is asserted for individual generators.

### SAT on a whole box

For each fixed r and large j there is a common computation on every v1 word of length at most b_r using only unary m and d_(r+2) as schedule data. Pad a well-formed word to length ≥m by appending m copies of a fixed tautology with name one. This preserves satisfiability even with zero original variables, with the original assignment recovered by truncation. The padded length is ≤b_(r+1) eventually. Enumerate all valid tables through d_(r+2) bits and simulate each for 2^d_(r+2) updates, freezing on halt and including emission on the final update. Accept only a verified answer and reject malformed inputs. Time is polynomial in b_(r+2)+2 including all table bits, checks, resets, output, padding and optional assignment recovery. At most 2^(d_(r+2)+1) descriptions are tested. The schedule guarantees success on every padded positive, since its least tier is at most r+1. Rounding the budgets upwards cannot create false positives. Thus every word in the box is decided correctly.

### Arbitrary fixed bounded truth

For each fixed bounded PV formula and each fixed input tier r, a deterministic procedure decides it on the entire box of parameters of total bit length ≤b_r, using a **fixed finite list** of these schedule indices and time ≤b_s for some fixed s. The same statement holds for producing a leading existential witness on positives or a leading universal counterexample on negatives.

Induct externally on formulas. Atoms and Boolean operations use fixed polynomial bounds in their input size, absorbed by finitely many squarings. For ∃v≤t(x) φ(x,v), the width of v and the cost to compute t fit a fixed later tier by PV term bounds. Use the child algorithm on that enlarged box. Compile a deterministic computation checking the guard and child truth on a padded binary field for v into an ordinary v1 satisfiability word, hardwiring x and the finitely many child indices. If the child time is ≤b_s, use an explicit 2^d_s cutoff and default on timeout. Increase s first to cover the guard and decoding. This avoids a nonuniform or unbounded verifier. The tableau is polynomial in b_s+2 by unrolling a fixed transition table on polynomially many cells, fixing constant wires, forbidding bad gate rows and requiring acceptance. Dense unary names cost at most quadratic in the wire count. Mention unused field bits by tautologies. Any satisfying answer projects to a valid v, and a genuine v supplies a tableau. All guessed inputs in range are in the child box. The earlier SAT procedure decides this compiled word and returns its witness using only another fixed number of tiers. Universal quantifiers follow by complementation. The compile-time recursions are on fixed formula syntax, never on the varying j.

Apply these computations to actual parameters by first simulating the finitely many unary generators with paired indices. Witness outputs remain in the hull. Induction on syntax, using witnesses and duals, gives agreement with the ambient ultrapower for all bounded PV formulas on hull arguments. Hence every true universal closure of such a formula holds. A failed induction interval with opposite endpoint truth would give an adjacent violation by ordinary bisection, using the same uniform bounded test on the entire interval. Its at most polynomially many calls on the parameter bit lengths still fit a fixed later tier. The resulting index is in the hull and truth agrees there. Prefix induction works with the same bound. Thus B holds.

### Early success even for arbitrary unary indices

In this hull take the fixed dovetailing controller u of PI-97 and k=2^m generated from unary m as a binary integer of m+1 bits. Every good pair has some fixed generator on a possibly different unary size ≤b_r, in time ≤b_r on the chosen sequence, and consequently length ≤b_r up to harmless framing. By stage b_r the controller has simulated that generator on that size for enough steps, eventually. This argument does not require a program for computing the sequence of sizes. Earlier verified acceptance is harmless. The controller's stage work, verification, head movements, two-tape simulation, output and resets have a fixed polynomial bound in b_r+2. Thus success occurs by b_s for fixed larger s. A buffer h of exactly b_s bits belongs to the hull by using **b_s itself as a unary index** for a copying generator, with time absorbed in one further tier. For j>s we have

    |h| = b_s ≤ b_j ≤ 2^(2^m) = 2^k ≤ (n+2)^k.

The Short and Hit predicates are open and descend to the hull, so no good pair witnesses Learly at this e,k. This contradicts proof in B. If k itself must be a represented length, the binary integer 2^m alone does not guarantee this. For a variant imposing that extra restriction, instead take k=m and require b_J≤2^m. This still covers the original growth assumption of PI-101.

## Z77b · Many hard words at every larger admissible length in a window

For any fixed positive integer d, the same proof allows a further demand on the hard F for a possibly larger common J. For **every** admissible raw bit length N with 2n≤N≤b_(r+d), there are at least b_(r+d) distinct positive extensions of F by tautologies at N, each missed by all tables through floor(log₂ b_(r+d)) bits by b_(r+d) steps. Here take n in [m,b_(J−d)] and assume the original PI-101 growth condition via b_j=g^j(m). Use the stronger schedule cap b_J≤2^(m/100) and early k=m. The small constant only ensures enough distinct padding choices. Negation would supply easy schedules of arbitrary depth and starting size defeating this augmented demand for every F.

For each admissible N in range the token difference t=(N−n)/3 is at least m/3. Reserve floor((t−77)/8) eight-token tautologies each independently ordering the two opposite signs on variable one. The remaining 77 to 84 tokens can be filled with eight- and eleven-token tautologies since the two lengths are coprime and every integer ≥70 is representable. For large m the number of choices exceeds 2^(m/100). Truncation of any verifying extension assignment recovers a verifying assignment of F, even at greatest index zero.

If no hard F meets both requirements, each positive in the revised interval either already has a short-table success or has such a success on one of the first b_(r+d) extensions at some N in range. Indeed, if every such extension at every N were missed and the original word were missed, that F would meet the augmented demand. For the SAT computation on the padded box of tier at most r+1, take rounded budget 2^d_(r+1+d), try the original and all admissible N through that bound, and generate at most that many distinct variants per N or all if fewer are available. For each try all tables through d_(r+1+d) bits and simulate through that rounded budget. Enumeration, lexicographic variant generation and all verification still take polynomial time in b_(r+1+d)+2. Only verified original assignments count. Every other step of Z77a applies unchanged. In particular r+1≤j−d eventually for each fixed r in the construction. For b_j=g^j(m) this gives a hard seed with this multiplicity at each admissible N in [2n,g^d(n)] only if the budget b_(r+d) dominates g^d(n), which follows by n≤b_r and monotonicity. Hence at least g^d(n) such words each resist the budget g^d(n). No density fraction or average-case conclusion is asserted.

## Scope and checks

No proof of Learly in the stronger theories is supplied or ruled out unconditionally. All consequences above are conditional on such a proof. They use no uniform bound on terms or induction complexity beyond each fixed stage. They neither transfer to the fixed quadratic nonproof nor resolve NoRef₂.

Run python3 -B verify.py --lean from atg for inherited checks. The following Python 3 arithmetic control checks all padding remainders and the rounding inequality on 10,000 integer cutoffs.

```python
for t in range(77,85):
    assert any((t-11*i)%8==0 for i in range(t//11+1))
for b in range(1,10001):
    d=(b-1).bit_length()
    assert b<=1<<d<2*b
print("Z77",8,10000)
```

Expected Z77 8 10000. The test does not formalize the model argument. Next ask whether the hard extensions can be required on a substantially larger family of length-preserving edits, or whether the logarithmic table budget can be raised without enumerating all descriptions.
