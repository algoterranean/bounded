# G122 · Exact mask obstruction and the price of rereading

Cycle 122, G for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Ordinary marked [v1](../Z/cycle32.md), all satisfying answers, Q(n)=(n+2)² inclusive. Mathematical arguments. No hardness hypothesis except where explicitly repeated.

## G122a · Audit of L121c

I pass [L121c](../L/cycle121.md) under its explicit proof-output convention. For safety on all positive extensions, any satisfying answer to the completed prefix with first bit one refutes safety by the added unit. Conversely a solution on an extension projects to one on that prefix. The given zero-bit answer rules out committing a one, using the negative unit extension too. In the reduction the fresh selector occurs once. Each private gate-variable occurrence belongs to one gate or selector clause and at most two cycle implications. When a gate has equal inputs its falsifying-row description remains valid after enforced equality. The planted valuation evaluates the gates with selector off. Activating the selector forces a satisfying valuation of the original question. The gate encoding and conversions have polynomial width even with unary names.

In [Oliveira, Lemma 5.9](https://arxiv.org/pdf/2504.04416#page=21) the falsifying extension assumes absence of an internal EF proof. In such an extension an alleged existing proof forbidding the lifted valuation would persist by its open check and contradict EF soundness. Thus [L92a](../L/cycle92.md)'s guarded transfer applies. The disjunction has open witness checks, so universal witnessing would decide SAT, impossible under P ≠ NP. A safety assertion without the EF output does not meet this argument. A degree-four occurrence, lost lift or nonpersistent proof guard would refute the audit.

## G122b · The restricted OR count is sharp even allowing any answer

For every k≥1 there are k positive words B₁,…,Bₖ with M=3k+1 names and unique answers y₁,…,yₖ. Take the table c which sweeps the input right at unit speed, both work tapes idle and no emissions, rejecting on the right sentinel. For these candidates [R120a](../R/cycle120.md) has H=2^k. A passive observer in [PI-134](../../proofs/passive120.md) sound on **all** positives, reporting at the first sentinel on entries indexed by I, needs at least 2^|I| different control states during the sweep. In particular solving the whole list costs at least H states. Preprocessing of the list, arbitrary recoding, table sharing and any answer choice are allowed. Failure of the bound on this list would refute the claim.

**Construction.** Use x₁,…,xₖ, a mode z and pairs u_{j,0},u_{j,1} for 1≤j≤k. Give them consecutive indices. A common header enforces exactly one x when z=0 and no x when z=1. For each j require exactly one of its pair when z=1 and neither when z=0. Implement by pairwise exclusions, the clause z OR all x, implications from each x to ¬z, and for each pair the two implications to z and clause ¬z OR both pair bits. With z=1 call the chosen subscript bits the key.

List subsets S of [k] by increasing size, ties lexicographically. Append a single clause C_S per subset, in this order of literal groups:

    all u_{j,1−S_j}     then all x_i with i in S   |   then all x_i with i outside S.

The bar is a cut, with no token inserted. S_j is the membership bit. Write the usual clause delimiters. Finally on B_i append the selector clause z OR x_i. Optionally before this selector add the same padding by tautologies on x₁ to every word.

Each C_S excludes key S in mode one. Consequently all B_i require mode zero, and the selector forces exactly x_i true with all other variables false. This is y_i. Throughout the common part every y_i survives. At the cut of C_S the current union on these rows is exactly S. Hence H=2^k. The construction costs polynomial time in its explicit size, O(k²2^k+k³) raw bits per unpadded word. All candidates have length M and first-scan delivery is within Q.

**Crossed input.** Let S precede T, and take i in T outside S. Follow the prefix through the cut of C_S with the suffix after the cut of C_T on B_i. This is a well-formed positive. In mode one use key T. Every remaining clause with a key test differs from T, including the merged clause whose test is S. Yet y_i fails the merged clause, since neither x group contains i. This positive alternative is essential. With only one-hot tests and no key the crossed input could be unsatisfiable and soundness on positives would impose no constraint.

**Tensor cut.** For S,T subsets of I and i in I, use the indicator that the observer fed the prefix through S and then the suffix from T with selector i reports y_i. Take the product over i once for each S,T. The resulting square matrix has diagonal one and zeros above the diagonal, so rank 2^|I| over every field. Its rows factor through the common finite state after the prefix. Even the product over all i still uses that same state, since the continuations start from the same prefix. Thus rank is at most the state count. This works with any nonlinear encoding of the state and no requirement to output a mask. Compare the communication [fooling set argument, Bun, Lecture 2](https://cs-people.bu.edu/mbun/courses/591_F19/notes/lec2.pdf#page=1). The triangular matrix and key guard here supply the complete proof.

## G122c · Polynomial sizes and a linear reread distance

For a polynomial-size version take k=ar with a a power of two. Partition the indices into a blocks of size r. Replace keys by a block address and an r-bit subset, using log₂ a+r pairs. Order the clauses by block and then size and lexicographic order within the block. S now denotes the corresponding subset of that block, the right group still contains every x outside S, and the key test uses all address and subset bits. The crossing proof applies within each block. If q control states suffice, every block meets I in at most log₂ q indices, so q≥2^(|I|/a). The unpadded size is O(k³+k²a2^r). For example take a=2^s and r=Cs for any fixed positive integer C. Covering half the list forces q≥a^(C/2). Thus even on polynomial-length families the needed polynomial degree can exceed any preselected constant. Compare the allowance-before-horizon requirement in PI-134. This example does not show that PB supplies such lists.

Pad before the selector by tautologies to a common padding length P at least the maximum unpadded length plus 10. Consider a sound decision after the first scan with arbitrary additional native computation from the passive sweep configuration. Count i in I only when it correctly delivers the answer within P further updates counting the first sentinel transition. The same rank bound holds. During those transitions neither the actual run nor the crossed run can inspect past the common padding toward the cut. On identical control states at two cuts the post-sentinel traces through this time coincide, including work and output. The shorter crossed input has at least P bits, so even its own Q covers the test. Here soundness means any such delivered answer must verify on every positive. Thus some input requires more than P≥|B_i|/2 additional updates for a sound full-cover scheme below the state bound.

A linear additional time suffices on these lists. From the right sentinel reverse once. Match the selector against a reverse suffix trie to choose y_i. Check the whole word on the same reverse pass with that candidate, tracking the largest name. The already scanned selector is prechecked in the trie. For every earlier clause, count strokes after a reversed terminator until the sign and OR that literal's value into the clause, rejecting on overflow or an unsatisfied clause. Require maximum M. On reaching the left sentinel emit y_i and accept on its last bit. All choices have polynomially many states in k including output chains and the 36 rows per state. This accepts only correct answers on positives and solves B_i in ≤2n+4+M updates, within Q for these n. The timing bound is restricted to the imposed silent sweep and sound reporting. A general native machine can store during the sweep or return later. There is no attribution of quadratic hardness to these formulas. Next test whether a controller with charged work-tape reuse can realize a similar tradeoff on the actual selected list while preserving other successes.

**Reproduction.** The Python 3 control checks all crossed pairs through k=7. Each surviving clause excludes its own key in mode one. The merged clause contains the suffix complement. This is a check on symbolic sets only.

```python
total=0
for k in range(1,8):
    full=(1<<k)-1
    seq=sorted(range(full+1),key=int.bit_count)
    for p,S in enumerate(seq):
        for q in range(p+1,len(seq)):
            T=seq[q]
            assert T not in seq[:p+1]+seq[q+1:]
            i=(T&~S)&-(T&~S)
            assert i and not (i&(S|(full^T)))
            total+=1
print("G122",total)
```

Expected G122 10795. No independence or unrestricted Many result follows.
