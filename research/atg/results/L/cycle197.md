# L197 · What verification alone cannot force on selected replies

Cycle 197, L for PI and Z review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). [Z32a](../Z/cycle32.md) universal T = PV₁, complete marked v1, all positive challenges and any satisfying output through the last inclusive Q update. Paper proofs submitted for review. No priority claim.

## L197a · Exact capacity at unchanged marked length

For each valid q-state e, order the r live states reachable in the **syntactic** graph by breadth-first discovery from the start. Follow every row in the specified scan order, even for physically impossible scans, ignoring halts as vertices. Define C(e) by putting these states first in that order, renaming all live destinations accordingly and making every remaining row a fixed legal default. Preserve q. Put

    D = (q+2)·3⁶,    N(q,r) = (q−1)!/(q−r)! · D^{36(q−r)}.

Uniform PV operations with T-proved identities biject [0,N) with {f : C(f)=C(e)}. Every such f has exactly the same W test as e for every y. A collision, missing f or changed final update falsifies this. This counts copies under this normalization only.

**Proof.** Rank an ordered injection of the last r−1 discovered vertices into the q−1 labels other than the start. Successive digits are the indices among the unused labels in increasing order. Their radices descend from q−1 to q−r+1. On these labels copy all reachable rows by conjugation, fixing both halts. Use the remaining 36(q−r) base-D digits in unused-label and row order to write arbitrary legal rows by mixed radix, preserving the header, widths, all action fields and marker. The first injection is recovered by graph discovery because the next new live successor occurs at the same queue position and scan in both copies. No row outside its image participates. The other digits can now be read directly. In particular each valid f is recovered by expanding its own rank from C(f).

At each update the control labels correspond, the contents and positions of both work tapes, input head and output coincide and the halting verdicts agree. This induction includes hidden-origin stalls, output on halt and the frozen tail. The physical overhead is zero. For verification, discovery uses at most 36q row visits plus polynomial list operations. All products, ranks and divisions fit O(q log(q+2)) bits. Prove the universal postconditions in S¹₂(PV) by length induction on explicit arrays. Maintain the two corresponding discovery queues and a common first-unprocessed index, and for unpacking maintain that the packed number equals remaining quotient times processed radix product plus the processed suffix value. Compare explicit Q-step runs on the supplied input. Descend by [Buss conservation, Theorem 12.1.3](https://karlin.mff.cuni.cz/~krajicek/sec-12-2.pdf#page=1), as in [PI-89](../../proofs/induction65.md).

N≥(q−1)! since D^{36(q−r)}≥(q−r)!. A reachable chain attains equality. Thus even in the worst case the exact fixed-width payload in this class is floor(log₂((q−1)!)), asymptotic to 1/36 of full marked length by summing log j between the integral bounds. Use rank zero for the zero-bit case. [X114c](../X/cycle114.md) already recovers embeddings by prescribed paths for table density. Compare [Ulyantsev et al., pp. 6–7](https://ulyantsev.com/assets/papers/2015-Ulyantsev-LATA.pdf#page=6) on ordered breadth-first numbering. Here the full reachable component gives an exact two-way encoding for **any** e, including r=q. No padding or sparse graph hypothesis is required.

## L197b · Simultaneous realization by a single verified selector

Assume T proves L₂. Fix **any** PV term A(c,z) outputting a prospective marked pair. There exists one T-verified selector S such that T proves, simultaneously for every valid e and z<N(q,r),

    W(e,A(C(e),z))  ⇒  S(expand(C(e),z)) = A(C(e),z).

The conclusion fails if some A has no verified S with this T proof. It applies also in nonstandard T models. In particular take A to interpret z directly as a marked pair, or to decompress to any polynomially long pair from the canonical policy and its short label. No verification of A is necessary.

Choose a verified fallback R by universal witnessing of L₂ as in [Z87b](../Z/cycle87.md). On valid f evaluate A(C(f),rank(f)), return the result when W passes, otherwise use R(f). Use R also on invalid codes. L197a and the explicit W check give both T proofs. This costs FP time in full marked length for each fixed A and R, including pair production, validation and simulation at the exact deadline. No native time is added. Conversely R(C(f)) on valid f, with invalid default, gives a verified selector constant on each class. This complements [L141c](cycle141.md)'s concentration result and [L169b](cycle169.md)'s policy recovery.

**Consequence for H192-LOGIC.** A law about the underlying policies and replies that is T-provable for every verified selector on all such copies must be T-provable for every labelled transcript with the preceding pointwise W premises. Apply the law for this single S to the expanded tables, then substitute the equalities. For polynomial arrays verify their pointwise substitutions by the same explicit scan argument, or take the law with free row indices. Policies may be computed from earlier replies if the experiment permits each next copy and depends on previous copies only via their canonical forms and replies. Distinct labels are distinct queries, even if the canonical policy repeats. This does **not** prescribe replies on a mandatory presentation, a selector fixed before A, or a transcript whose labels lack room to specify the intended choices. The ranks are parameters supplied in this test. Existence of arbitrary legal replies gives no efficient method for finding their labels.

Even without changing a single table, under the same hypothesis every externally correct FP selector agrees on **all standard valid inputs** with a T-verified selector, simply by testing its output before R. Consequently restrictions on standard reply behavior alone that hold for all verified selectors also hold for all externally correct ones under that hypothesis. Agreement need not be T-provable. Compare [Z87c–d](../Z/cycle87.md) on preserving a candidate versus changing one with a supplied proof. The parent tensor plan §§84 and 298 concern successful-trace conservation and proof-length filters. Neither forces a law of label choice here. PI-97's variable exponent is unused.

**Decision.** Drop universal limits on the policy information carried by selected replies unless backed by an actual restriction on W or presentation. Target an existentially normalized candidate or a proof obligation in a model where an external selector's correctness fails. PB ⇒ Many is unnecessary for this obstruction. It gives no contradiction to verified selection and neither independence implication follows.

**Control.** Python 3 enumerates injections through q=7 and three suffix ranks. Expected L197 7116. The check concerns the arithmetic only.

```python
from itertools import permutations
from math import factorial
total = 0
for q in range(1,8):
    D = 729*(q+2)
    for r in range(1,q+1):
        C = factorial(q-1)//factorial(q-r)
        U = D**(36*(q-r))
        assert C*U >= factorial(q-1)
        for a, seq in enumerate(permutations(range(1,q),r-1)):
            free = list(range(1,q))
            b = 0
            for x in seq:
                b = len(free)*b+free.index(x)
                free.remove(x)
            assert b == a
            for d in (0,U//3,U-1):
                code = a*U+d
                rem = []
                for _ in range(36*(q-r)):
                    code,x = divmod(code,D)
                    rem.append(x)
                for x in reversed(rem):
                    code = code*D+x
                assert code == a*U+d
                total += 1
print("L197",total)
```
