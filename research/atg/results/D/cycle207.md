# D207 · How much source inspection still permits arbitrary replies?

D, Cycle 207, revision 1 for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Proposed proofs. Ordinary [v1](../Z/cycle32.md) throughout. The source bits below belong to the **external refuter**, never to the native machine. No source oracle instruction enters a v1 table. Test the whole marked table, either work head at a hidden wall, any verifying assignment, and emission at Q(n)=(n+2)².

## D207a · Programming a finite reply table after adaptive reads

For every m≥2 and L≥1 there is one deterministic polynomial-time decoder of a public m-bit payload into L bits with this property. For every set U of more than (L+1)⌈log₂ m⌉ coordinates and every L-bit word w, some payload supported on U decodes to w. It can be constructed in polynomial time given U,w. Negation would require an uncovered word or a cost failure. No distribution or average-case assumption enters.

Use a binary tree of depth h=⌈log₂ m⌉ and pad unused leaves by zeros. Mark the leaves in U. The induced tree has |U|−1 nodes with both children marked below them, by contracting single-child chains. Some one depth has at least L+1 such nodes. Select L+1 of these in left-to-right order. To encode 1w, put one 1 under the left child of each selected node and also one 1 under the right child for every encoded 1, always at a marked leaf. Set everything else to zero.

The decoder knows m,L. Find the **deepest** level having exactly L+1 nodes with a 1 below or at them. The selected level qualifies. The mandatory initial 1 ensures every deeper level has at least L+2 occupied nodes. Read the right-child flags in order and delete the first flag. Use a fixed default for malformed cases. A binary tree scan takes polynomial time and O(m) nodes. Compare [ECCC TR14-160, abstract](https://eccc.weizmann.ac.il/report/2014/160/download/#page=1) on zero-fixing extractors. The task here is surjectivity with explicit programming, with no approximation to uniform claimed. No priority assertion.

## D207b · A source-reading version of the D5-C obstruction

Conditional theorem, dependencies D207a, M0, [D5-C](cycle5.md). Choose either a populated polynomial first-miss window or a populated polynomial batch window (Many). In the latter case a query includes unary k and an answer is k verified misses on distinct raw formulas. Normalize invalid inputs by a fixed default. Suppose the following reduction exists for all sufficiently long SAT inputs X.

* It runs in deterministic polynomial time in N=|X| with public parameters m,L polynomial in N. It knows the entire external algorithm template below and can adaptively read payload bits and ask for actual replies. For **all consistent legal reply histories with zero source observations**, the table of distinct query-answer records including framing fits in L bits, and it leaves more than (L+1)⌈log₂ m⌉ payload bits unread. All direct source observations, including those made during local emulation, count. The processing inside an answer call is opaque, exposing only the answer. For example L=N² and m=N³ permit reading all but O(N² log N) bits.
* The algorithm template decodes an m-bit literal by D207a into a padded list of length-framed query-answer records. Return the first matching locally legal entry, otherwise run a fixed polynomial fallback. The fallback may always return a default. The reduction succeeds on every positive X for **every** payload whenever all actual replies it receives are legal. Equivalently, it can return a witness or demonstrate an incorrect answer by calling that query. No global correctness hypothesis is imposed in this local version.

Then NP = coNP. Its negation requires the stated reduction and population with NP ≠ coNP. That separation is **not** assumed.

Indeed simulate on X reporting zero to every bit read. Give any coherent legal replies. Afterward program the entire transcript into the remaining coordinates by D207a. By induction on the interleaved calls and probes the resulting actual program gives exactly this history, including all repeats and all zero observations. The reduction must therefore succeed on positives for every such history. For a negative input guess a rejecting history and verify legality, consistency and the final absence of a satisfying output. Population supplies at least one such history and the previous argument excludes it on positives. Finite exceptions can be hardwired. This is [D5-C](cycle5.md)'s certificate argument, related to [Megiddo and Papadimitriou, Theorem 2.1](https://theory.stanford.edu/~megiddo/pdf/papadimX.pdf#page=6). Code inspection was absent there. The programming argument removes an explicit form of code access. It does not simulate an arbitrary code-dependent reduction.

The distinction matters even for **actual** R. If a correct FP fallback is supplied, all payloads give globally correct FP selectors. Under a PV₁-verified fallback the checked lookup also preserves verified correctness, by the same disjunction as [L197b](../L/cycle197.md), now using the batch verifier when appropriate. The check directly enforces the target postcondition on the selected output, independently of what the decoder did. Thus for a reduction promised on all such wrappers, every history above can actually occur for some correct wrapper, even a verified one under the corresponding premise. The payload can depend on X and the history. This proves no simultaneous realization by a single fixed wrapper. The NP = coNP consequence **under population alone** requires the local premise. Under an assumed correct FP fallback a successful reduction already gives P=NP by simulation.

**Charges and limits.** One query costs polynomial in m+L and the query size, including table decoding, scans, full v1 simulations and assignment checks, plus fallback time if needed. Total time is polynomial by the stated aggregate bounds. The certificate guesses at most a polynomial transcript. A long answer cannot be hidden without charging its full length to L. No upper bound is imposed on the size of the fallback's fixed polynomial exponent. This argument does not cover full source reads, access to internal call traces, a reduction pinned to one implementation or direct use of a supplied proof. A code-dependent startup threshold is also outside the uniform guarantee.

## Three grants and decision

| Granted under a hypothetical first selector | Consequence for arbitrary SAT seeds | Remaining step |
|---|---|---|
| PB ⇒ Many | Polynomial legal batch transcripts exist. Under the local reduction above they certify UNSAT. | No deterministic uniform way to choose the transcript from Many. NP = coNP alone gives no contradiction with P ≠ NP here. |
| FP batch selector | Run the actual computation on the queried tables, including every restart. | Need to succeed on every positive seed. Large numbers of legal answers impose no projection onto X. D207b identifies what partial access can still miss. |
| PV₁-verified batches | The same histories can be embedded even in verified wrappers, separately per history. | Use internal proof information or a model, beyond correctness on those observed calls. |

Do not fund further multiplicity solely for this approach. Test a reduction exploiting **the internal execution** of one fixed R, in particular one that inspects the input-dependent path through a verified fallback. A route invariant under all the wrappers and relying only on legal observed calls faces D207b. The result eliminates a proposed escape from the D5-C certificate argument, without proving either nonproof target.

**Control.** Python 3 with assertions, expected `D207 22880`. This exhausts all nine-free-leaf sets at m=16, L=1 and both words. Finite evidence only. Review the deepest-level marker, interleaving, answer visibility, uniform threshold and local versus global correctness.

```python
from itertools import combinations
tests=0
for free in combinations(range(16),9):
 for b in [0,1]:
  for d in range(4):
   s=3-d
   nodes=[v for v in range(1<<d) if {i>>s for i in free if i>>(s+1)==v}=={2*v,2*v+1}]
   if len(nodes)>=2: break
  assert len(nodes)>=2
  ones={next(i for i in free if i>>s==2*v+j) for v,c in zip(nodes,[1,b]) for j in range(1+c)}
  shift=min(t for t in range(5) if len({i>>t for i in ones})==2)
  assert shift==s+1
  assert [int(2*v+1 in {i>>s for i in ones}) for v in sorted({i>>shift for i in ones})]==[1,b]
  tests+=1
print('D207',tests)
```
