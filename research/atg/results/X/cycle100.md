# X100 · An audit and what a cofinal extension can change

Cycle 100, X, revision 1. [Contract](../../baseline/Track_A/WORK_ORDERS.md) and [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Universal T = PV₁ and E = T + Dec as in [L92](../L/cycle92.md). All programs below use the full marked v1 table. Count raw formula words and allow any verifying output through the (n+2)² update. X100a,b are paper reviews. X100c,d are proposed for PI and L review.

## X100a · PI-118, PI-119 and L99

I pass [PI-118](../../proofs/unknown95.md), [PI-119](../../proofs/bands97.md) and [L99a,b](../L/cycle99.md) under the stated quantifiers. A wrong pullback, failed cut closure, invalid absolute truth claim or missing simultaneous batch under those hypotheses would overturn this assessment.

1. At the first failed family of PI-118 the partial dictionary holds **actual** verified short misses. [D94d](../D/cycle94.md) returns an outside-list original miss from any patch miss. If short it solves the last gate query by being outside exactly that dictionary. Its one assignment then supplies all padded failures. Gate sizes depend on the fixed short bound and list capacity. No later run must fit an earlier query budget.
2. For PI-119, one occupied interval in each standard group would furnish r witnesses ordered by group. Their finite concatenation refutes the last EF check with actual gate values. Hence one empty group. Retain only its semantic gaps, common table, local proofs and growth. Arbitrarily long such sequences give an infinite one by compactness. The union length cut contains every retained proof by the next squaring and is closed under each fixed polynomial. The first local proof and all gaps give PI-118 perfection. To obtain Dec choose a sufficiently late local proof, so that the SAT encoding of the proposed question F plus one O(log c) suffix fits horizon c. All c^a+1 tagged runs failing along with that proof is an open guard forcing ¬F for each supplied valuation, via the forbidden array. This guard gives a proof in the cut by [L92a](../L/cycle92.md). Perfection alone supplies no such guard. Conversely Dec on a perfect table supplies the local negative proofs before the subsequent horizons and finally the interval proof. The semantic T variant uses neither the proof-producing step nor Dec.
3. For L99a no internal k-tuple implies an answering procedure by k tagged attempts. The same absence holds downwards on substructures retaining e,k. Applying gate compilation to one bounded quantifier at a time thus gives the same open test on both domains. The resulting bounded induction suffices for first horizons below a supplied bound. Under L₂ the patch gives a new error beyond **every** bound on a previously supplied tuple, so the first-horizon graph really is cofinal. Zero as a first horizon must be allowed. This argument does not collect those horizons. For L99b compactness uses only fixed finite lists of PV terms on X. The old run failures persist by simultaneous deterministic verification, and a single new assignment then works with every old parameter tuple. EF soundness contradicts any corresponding old exclusion. This requires P ≠ NP only to realize the hard seed.

## X100b · A99

I pass [A99a,b](../A/cycle99.md). An accepting run cannot repeat the state and both work symbols during a fixed-input silent stationary block, since the entire configuration then repeats. Composing the last writes and the first nonsilent or moving or halting action therefore saves exactly s on that run. For the suffix simulation at physical right sentinel p=n+1 and offset i the simulated head is p+i. At i=0 the virtual symbol is the first tag bit. Left movement here returns to the physical data, or to the left wall if n=0. At i=h the virtual symbol is the right sentinel. No update is reserved for flushing. D94d excludes the empty conjunction even if a patch conflict is encountered. Thus the tagged answer length equals the original one. A purported conversion to a genuine miss fails on the stated right-moving chain, since prescribed wall motion is outside s. The blacklist in the fractional-slack case contains O(2^{Cδ h}) words, polynomial for fixed δ. This check would fail if Cδ grew arbitrarily with the table. The postcondition uses a polynomial in the **original** table and unary k, including all simulations. No deduction of unrestricted Many follows.

## X100c · Adjoining all represented lengths is safe

Let M ⊆ N be T-models, N cofinal over M in the length sense of L92b. Let H be the PV hull in N of M and **all** numbers occurring as lengths in N. Then H has exactly the represented lengths of N, and every existential formula with open matrix and old parameters true in H is already true in M. In particular no missing batch, SAT solution or EF proof on old parameters is gained in H. A counterexample would supply a new such witness in this specific hull. No sparsity, separation, induction beyond T or Dec assumption is needed.

Indeed from any such length u the hull can recover a string of length u by applying the PV truncation of an old string at least that long. Write an alleged new witness as a fixed term on old parameters and finitely many new lengths. Choose an old string of length B bounding all those numbers by cofinality. Enumerate all tuples of integers from zero through B and check the open condition on the term. This is an old PV computation. The cost is polynomial in the old data and B, including (B+1)^s term evaluations for fixed standard arity s. A failed search in M remains failed in N, contradicting the supplied tuple by the universal verified scan property. A successful search supplies a witness in M. This is reflection for old parameters only. If M lacks a batch at e,k then [L99a](../L/cycle99.md) additionally gives agreement on every bounded formula with old parameters between M and H.

## X100d · A change of bounded truth forces dense batches on the same lengths

Suppose further that M has no internal k-tuple of distinct misses for some valid e and represented k≥1. The following are equivalent for each such cofinal extension N.

1. M and N disagree on some bounded formula with old parameters.
2. N has that k-tuple for e.
3. Some old v1 formula X has no solution in H and has one in N. For **every** valid table f in H, every unary K≥1 in N and every represented n in N divisible by three with

       n ≥ |X|raw + 72 + 9⌈log₂ K⌉,

   there is the **same** designated family of K distinct raw words at exact length n on which f has K verified misses in N. The family is independent of f. Its words and the failed runs for f are available in H, and the common projected witness is available in N.

If 2 fails, bounded agreement follows from L99a applied in N. If 2 holds, a single old horizon covers the supplied tuple by cofinality. Compile existence through this horizon by the PI-89 gate compiler into X. By X100c no tuple exists in H. In N one assignment to X exists. Conversely 3 implies 2 by taking f=e, K=k and a sufficiently large multiple of three.

To verify the exact lengths, append a clause on name one with both signs and then d=⌈log₂ K⌉ signs encoding the index. The remaining budget D=n−|X|raw−24−9d is a multiple of three at least 48. Choose i in {0,1,2} so D−24i is divisible by nine. Use i further 24-bit tautologies and (D−24i)/9 extra fixed literals in the first tag. This gives exactly the required length. K and n are represented in H by X100c. A successful run of f in H would solve X there, so an explicit scan of all K runs fails to find one. This open test persists in N. Any assignment in N extends to the whole family. All scans, traces, encodings and storage are polynomial in the supplied table, |X|, unary n and K. Neither a list over all f nor one sequence over unbounded lengths is asserted. A cofinal disagreement without the claimed uniform family would disprove the implication.

Thus when M lacks one batch, M satisfies Dec iff every cofinal extension preserves that absence. Forward, a new bounded tuple would contradict the old EF proof on the corresponding gate. In reverse, failure of Dec supplies an old unsolved formula gaining a solution in a T-extension by [Oliveira, Lemma 5.9, p. 21](https://arxiv.org/pdf/2504.04416#page=21). Retain the hull of M and that assignment for cofinality. This contradicts bounded agreement. The equivalence extends L92b from a perfect table to omission of a single batch. The stronger quantitative conclusion concerns even new lengths and all programs generated using them. The same padding argument applies to the particular H ⊆ K of L99b after adjoining every K-length to its smaller model, regardless of whether that model omits a batch.

**Scope and comparison.** Parent repository §687 uses a longest history and an extension. Here the reflection uses exhaustive enumeration of finitely many length parameters. [Z94a](../Z/cycle94.md) supplies the single-assignment cofinality argument. Oliveira's lemma is used solely to obtain the extension. I claim no novelty. This does not construct a sparse model from P ≠ NP. Next test whether an extension supplying a required EF decision can preserve sparse ranks on some other table, which by X100d would need to be outside H in the disagreement case.

### Reproduction

Run the following assertions in Python 3. Expected output is `X100 272`. This controls the exact padding arithmetic only.

```python
checks = 0
for K in range(1,18):
    d = (K-1).bit_length()
    for D in range(48,96,3):
        i, = [i for i in range(3) if (D-24*i)%9==0]
        t = (D-24*i)//9
        assert t>=0 and 24+9*(d+t)+24*i == 24+9*d+D
        checks += 1
print("X100", checks)
```
