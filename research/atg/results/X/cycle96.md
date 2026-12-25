# X96 · Guarding the trie and the distinction between two product costs

X, Cycle 96, revision 1 for D and PI review. [Contract](../../baseline/Track_A/WORK_ORDERS.md) and [record](../../baseline/Track_A/CLAIM_TEMPLATE.md). Ordinary v1 inclusive (n+2)², any verifying answer, full code, uncapped selected formula. External mathematics. The logical consequences use universal PV₁ as in [PI-89](../../proofs/induction65.md). No complexity hypothesis except the explicit hard-seed application of D94c.

## X96a · Audit of D94a–d

**Pass** for the specified finite lists, arbitrary original programs and single-call transformation in [D94](../D/cycle94.md). A broken transition on one legal branch, a failed PV postcondition or a nonpolynomial cost at fixed selector exponent would refute the corresponding assertion.

On a prefix of j matched bits, just after update j+1, the physical head is at j+1 counting the left sentinel as zero. All earlier physical and virtual scans were at positions ≤j. For every continuation of this prefix the simulated work configuration, emitted prefix, state, virtual position and possible frozen halt are identical. At a matching right sentinel this gives exactly the precommit string needed by compatibility. The remaining answer suffix has length ≤n for all positive words by unary encoding. In particular at n=0 compatible output is empty and the table can accept on update 2.

At a mismatch in position D copy a held halt on the first divergent transition. Otherwise the virtual head is at most D. At equality simulate with this very scan and resume the ordinary direct program. When behind, hold the real head still, consult only positions <D in the stored prefix, and release each new halt on its transition. One-step moves cannot jump over D. A lagging simulation need never catch up. Every run keeps exactly the work configuration of the input program while active and the same emitted sequence upon halt, preserving the inclusive final update. Frozen accepting statuses are released by n+2 even if the input was shorter than every matching member. No assumption on spare time or work tape alphabet enters.

A conflict with any supplied assignment, even one of many, is irrevocable on extensions adding a unit clause at the disagreed index. An excess bit instead uses the next name. Repetition supplies a longer positive word. The patched program in the iterative argument is always compiled from the original on distinct listed entries. Checking a shrinking list of unmarked positions is polynomial induction on the represented list, with no counting principle for arbitrary injections. The direct compiler D94d is stronger. Try the original program on one tautologically padded copy per distinct syntactically well-formed listed word. A success gives a valid projection, and a failure can be used upon receipt of a satisfying assignment for that word. In particular the latter branch never has to solve a negative listed word. Testing the common-prefix and padding invariants on supplied runs in S¹₂(PV) gives universal PV postconditions by the same descent as PI-89. The pullback is available even inside nonstandard models without a selector hypothesis. A T proof of a verified selector suffices for the uniform ePK conclusion via [Z87b](../Z/cycle87.md), retaining the additional free list input.

The P ≠ NP consequence uses fixed uniform experiments and uniformly enumerable polynomial-size transformations. If every sufficiently long positive seed had a hit among these answers, finite correction and deterministic verification decide SAT. One cannot replace the simultaneous uniform experiment by separately chosen seed-dependent families. The single-call result leaves open iterating a polynomial number of times with polynomially bounded total output size.

## X96b · Smaller single-call compiler

In D94a,d take L the total length including delimiters of the input dictionary or forbidden list, and q the original state count. The patched machine needs only O((q+2)(L+2)²) states, and D94d's test paddings can all have length O(L+1). The universal postconditions are unchanged. A table, list or transition defeating the compiler at this cost would refute the claim.

For each matching trie node compute the unique common simulated configuration through update j+1 just described, offline, on its length-j prefix. This uses polynomially many polynomial traces. At runtime a matching control state need store **only that node**. The current virtual input symbol either comes from the stored prefix or equals the current scan. Under a matched data extension the next control state is its child. The transition continues performing the actual writes, work-head moves and emission of the virtual machine. Impossible work scans can have arbitrary defaults. Held halt, output count and virtual position can all be read off from the node at construction time. Use a separate initial state for the left sentinel. On matched terminal branches the suffix chain is linear in the total listed data. In lag mode after a divergence the data needed are the mismatch parent node, virtual position and active simulated state. The emitted count is no longer relevant there. Summing j+1 over trie nodes costs O((L+2)²). Direct mode costs q states. The invariant for each matched node compares with its precomputed trace and that for lag mode is as above, still checked by induction over the compared prefixes.

For padding, append one tautology on the fresh next name and L+1 copies of a tautology on name one. The largest name increases by exactly one even on the empty formula. Project by deleting that last bit. This costs O(L+1) per padded scan in word length. Deterministic run simulation, writing rows and the entire compilation are still charged polynomial time in q+L. No analogous reduction in the native runtime of the supplied selector is inferred.

## X96c · PI-117 audit

**Pass** for all finite nonempty factors and the stated answering channels in [PI-117](../../proofs/product94.md). A violated product identity, channel lower bound or proposed strict separation refutes the corresponding result. In the application use [R12a](../R/cycle12.md) tables with their allowed menu, payload and onset quantifiers.

On the subspace of functions vanishing outside S the norm of expectation under absolute Fourier sum is 1/B(S), by rescaling any nonzero-mean test. An independent finite dual check minimizes the largest coefficient magnitude of h with h restricted to S equal to one. If a smaller cube of coefficients has no such h, strictly separate its restriction image from the constant-one vector. The separating linear functional is a real weighting of S. Extend that weighting by zero outside S as g with the normalization for uniform pairing, orienting so E g>0. Its maximum on the restricted cube of radius r is exactly r A(g), by summing coefficient signs. Thus E g>r A(g), forcing r<1/B(S). The minimum exists and equals 1/B(S). The tensor of dual minimizers is feasible against every supported joint test and the product of primal tests saturates it. A channel preserving the acceptance implication pushes signed supported tests to supported tests regardless of output dependence, so [X93b](cycle93.md) applies without an extra density factor. Cartesian auxiliary sets cancel because B is finite and positive. If an auxiliary input may be returned only on successful *subsets* of its required domain, cancellation needs a different argument.

For a failure distribution of bias ε>0 the dual (1+ε−Nν)/(1+ε) has all coefficients bounded by ε/(1+ε). The precomputation, keys, resets and sorted joins in PI-116 and X93e give the indicated distributions on each actual missed word independently of the other factors. Their product requires no joint replay machine. In the candidate example the verdict is conditional on a regular extension to the **whole** input cube. A constant correct output on that cube may have no such extension. If the input family occupies a flat, its normalized indicator has cost at most 2^r. The AND bound then follows from the full regular map and does not assert a gate lower bound for arbitrary answering algorithms.

## X96d · Exact one-sided cost on unequal blocks

For i=1,…,t let N_i≥2 be powers of two, S_i the nonzero binary words on log₂ N_i bits. Set

    p = Σ_i 1/N_i,   δ = (1−p)/(t−p),   a_i=N_i−1.

If p<1 and δ(a_i a_j−a_i−a_j)≥1 for every distinct i,j then

    C(∏ S_i) = 1/δ,         B(∏ S_i)=2^t.

Any disagreement on such a tuple falsifies the claim. This gives PI-117's precise linear-versus-exponential gap. For common N≥4 the conditions hold for 1≤t≤N−2. The case t=1 works also at N=2. These sets use one disjunction per block of distinct names. They are test cases for the costs, with an immediate all-ones answer.

Let b_i average the nonconstant characters on block i. Its values are one at zero and −1/a_i elsewhere. The mean-one function

    g = 1 − Σ_i (1−1/N_i) b_i / (1−p)

is zero when exactly one block vanishes and negative when more vanish. The nonconstant Fourier mass is 1/δ. Conversely choose the single vanishing block i with probability (1+δa_i)/N_i, summing to one, and draw the other blocks independently uniformly nonzero. A character acting nontrivially on exactly the blocks in a nonempty set J has absolute mean

    (|J|−1+δ Σ_{i∈J} a_i) / ∏_{i∈J} a_i.

This equals δ at singletons and is at most δ for pairs by the premise. On adjoining j to any nonempty J, the required increase on the numerator side is 1+δa_j. The increase of δ times the product is at least δ a_i(a_j−1) for any i in J, which covers it by the pair condition. Thus the distribution supported on failures has bias δ. Pairing with any feasible test yields the reverse bound by [X86c](cycle86.md). The B identity follows from PI-117. For equal sizes the pair condition reduces to (N−t)(N−3)≥t, true through N−2.

For comparison with the earlier sign products see the parent repository §37 in doc/plan/tensor_pv1/37_SAME_TYPE.md and [Hatami, Chapter 23](https://cs.mcgill.ca/~hatami/Boolean_function_analysis.pdf#page=139) on Fourier algebra norms. No external dual estimate is required. Next test whether a common regular extension can be extracted from a fixed ePK certificate without assuming the selector itself is balanced. Neither audit supplies PV₁ nonproof or NoRef₂.

### Control

Run this Python 3 fence with assertions enabled. It checks all block subsets under the numerical conditions on the displayed finite range. It does not simulate the full compiler.

```python
from fractions import Fraction
from itertools import combinations_with_replacement, combinations
from math import prod

tested = 0
for t in range(1,8):
    for ns in combinations_with_replacement((2,4,8,16,32),t):
        p = sum(Fraction(1,n) for n in ns)
        if p >= 1:
            continue
        delta = (1-p)/(t-p)
        a = tuple(n-1 for n in ns)
        if any(delta*(u*v-u-v)<1 for u,v in combinations(a,2)):
            continue
        assert sum((1+delta*u)/(1+u) for u in a) == 1
        for size in range(1,t+1):
            for w in combinations(a,size):
                assert (size-1+delta*sum(w))/prod(w) <= delta
        tested += 1
print("X96", tested)
```

Expected output is `X96 165`.
