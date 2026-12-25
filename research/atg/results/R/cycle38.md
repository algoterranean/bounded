# R38 · Adaptive low-degree tests and actual replies

R, Cycle 38. Independent audit of [A36](../A/cycle36.md) and an extension. The original [contract](../../baseline/Track_A/WORK_ORDERS.md), v1 conventions, [R12a](cycle12.md) and [PI-31](../../proofs/packing.md) apply. I distinguish prediction from the actual choice of a challenge. There is no hardness hypothesis. These are external mathematical claims with no proof transfer to a bounded theory.

## A36a,b pass

I reconstructed the payload algorithm. Write polynomials in squarefree monomials over the binary field. For L zero-at-zero polynomials of degree ≤d, take Z₁(L)=L+1 and Z_d(L)=(L+1)Z_{d−1}(L(L+2)^d) for d>1. In L+1 disjoint blocks of the smaller size successively seek independent vectors v. To extend a list with span parametrized by Vx, require every **nonconstant** x coefficient in f(Vx+v)+f(Vx) to vanish. Each test vanishes at v=0 and has degree at most d−1 in v. There are at most L(L+2)^d of them. Induction produces a nonzero v in the next block. On adjoining v with parameter y the value changes by y f(v), so all restrictions are linear at the end. Their common kernel contains a nonzero vector. For d=1 use the kernel directly. This proves the recursion, including any diagonal terms after multilinear reduction.

For h prescribed blocks at any A, including **all** x coefficients in f(A+Vx+v)+f(A+Vx) now asks for at most L(h+2)^d zero-at-zero polynomials of degree ≤d in v. The just-proved lemma finds a direction in a fresh block of B=Z_d(L(h+2)^d) bits. Thus all old and new directions together preserve all L predictions, even when the directions subsequently selected in different rows are added simultaneously. The coefficient expansion and linear algebra take deterministic polynomial time for fixed d. They act on the externally supplied bit functions.

With r=⌈log₂(4M)⌉ directions per row and b=⌈log₂(4MrB)⌉, the A36 linear functional indexed by two b-bit strings works. On a nonzero row of length rB its mean sign is the root fraction of a nonzero polynomial of degree <rB over the field of size 2^b. Averaging signs over a row subspace gives the probability of annihilating it, bounded by 2^(−r)+1/(4M). The total failure bound over M rows is at most 1/2. Enumerate functionals and choose one hitting every row subspace. Each row either needs no change or one direction to match its label. This reasoning never requires a uniformly random basis. Construction of the field, hashes and devices as specified in A36 is polynomial, with the small address cost checked below.

In A36b interpolation for a reported slot uses all monomial rows of degree ≤d including the constant. At each valid reply its reported vector cannot equal the interpolated one at this payload, since the latter was tried. A dependent row therefore contradicts a previous linear relation, of even support because of the constant coordinate. An independent row raises the appropriate rank. The advertised polynomial bound follows. In contrast [R36b](cycle36.md) uses a separate search oracle on the dense schedule. I see no step in A36 requiring that oracle.

## R38a · Preserve only the decision paths actually taken

Fix integers d,c≥1. With k sufficiently large depending on d,c take either A36 schedule

    t=min(w,⌊log₂ n⌋),    w=⌊log₂ q⌋,    J_t=2^⌊t/k⌋,
    M_t=t² or M_t=2^⌊t/k⌋,    V_t=t+2+2^⌊t/k⌋.

Use the same fixed deterministic decoder costing O(n polylog(n+2)) including the output. A seed is acceptable on F if the decoder on F, t and this seed produces **any** verifying assignment. At sufficiently large q and actual failures n>⌊w/4⌋. Include all 1≤t≤w in the construction.

There is a polynomial-time family of q-state legal tables E(A) on p free bits, independent of the predictions, with the following property. For each group (t,j), 1≤j≤J_t, let an arbitrary deterministic decision procedure on A branch on at most V_t^c polynomial tests of degree ≤d, with one bit per test. The choice of each polynomial may depend on the whole preceding branch. The M_t-bit leaf label may be arbitrary. Test and leaf definitions can depend on q and the group, with no other access to A. For **every** such collection there is one A at which every verified failure on E(A) excludes every predicted label at its own scale. Selection of the scale, j and formula has no restriction. For explicit procedures with polynomial-time access to the tested polynomials as coefficient lists and to the leaf reached, A is obtainable in deterministic polynomial time. The opposite would give qualifying predictors covering some verified failure at every payload for arbitrarily large q, or a failure of the indicated algorithm on an explicitly evaluable collection.

The crucial point is to preserve the values of the polynomials occurring on a path, including earlier tests determining which later ones to use. By induction the leaf cannot change as long as those values are unchanged. For nondecreasing intervals and arbitrary order within an interval, maintain installed labels, together with these tests for each retained label. To install a new group evaluate its procedure at the present A. Use the audited A36 directions in that group's private rows to preserve all retained test values and the current ones while matching the reached label with an enumerated functional. The other installed row outputs are unaffected because their rows are disjoint. Applying this in increasing scale order proves simultaneous agreement. A single matched function suffices per label, but every possible function is an allowed native trial.

For the resource bounds and the online variant below, partition scales into intervals I_a=[2^a, min(w,2^(a+1)−1)] for a=0,1,…,⌊log₂ w⌋. Let T_a be the greatest member. At a group in I_a allocate rows using

    L_a = 1+ ∑_{u≤T_a} J_u V_u^c,
    h=M_t⌈log₂(4M_t)⌉,    B=Z_d(L_a(h+2)^d).

Zero tests can pad the system. This allows locking **any order within an interval**. A later interval may have to be discarded when an earlier one is updated.

## R38b · An online obstruction even with unknown output functions

Fix an FP responder and any FP rule on the current payload, response and previous transcript. On a verified response it reports a slot j, an acceptable seed v at the received scale t, and ≤V_t^c explicit tests of degree ≤d on A, possibly none. The rule may instead abstain. For all sufficiently large q a deterministic polynomial-time experiment makes at most

    ∏_a (1+G_a)      actual calls,       G_a=∑_{t∈I_a} J_t,

and produces a miss, abstention, invalid report or two actual calls at one group where every test listed on the earlier call has identical values on the two payloads yet the reported seed differs. All these outcomes are directly checkable. A negation would supply valid reports avoiding every listed outcome on that many calls at arbitrarily large q.

Initialize A to zero with no groups installed. On returning a valid report for a group already installed, its retained tests have stayed unchanged since installation. Its old label is still a trial and cannot be acceptable on the current verified failure. This yields the two calls. Otherwise erase the records in strictly later intervals. Their payload bits may remain in place. Use the current reported tests and seed to perform the installation of R38a, with at most L_a tests including those retained. The next call uses that updated payload. In particular no unobserved leaf, degree-d interpolation of a nonlinear output, or prior knowledge of any decision procedure is required.

Each nonterminating call increases lexicographically the vector of installed counts in increasing interval order. The earliest changed coordinate increases by one. The number of states of this counter is at most the displayed product, and the initial vector is zero. Moreover

    log₂ ∏_a (1+G_a) ≤ ∑_a (2+a+T_a/k) = O((log(w+2))²+w/k),

so the bound is polynomial in q. Repeated independent resets of each individual scale could instead lead to a quadratic exponent in w. The interval grouping avoids that loss.

As a consequence, for a given collection of public sketches consisting of the stated number of tests per group, even **unknown** functions of their values cannot consistently predict all the reported seeds on this transcript. The same applies to purported decision paths if the earlier tests describe the reached branch. A syntactically legal path need not be a genuine certificate, but the two calls falsify the assertion that its values force the reported label for that group. Dependence on unreported alternative satisfying outputs is unrestricted. The theorem does not infer that an arbitrary selector can be labeled this way.

## Accounting and controls

For t in I_a one has T_a<2t and 2^⌊T_a/k⌋≤2(2^⌊t/k⌋)². Thus L_a, h, B, the individual message count J_t 2^(2b) and their combinations in fixed algorithms are bounded by fixed polynomials in V_t whose degrees depend on d,c independently of k. The bound covers summing all scales through T_a and straightforward enumeration of field elements. The finite control may use k as a fixed integer. Whole-word alignment as in [R32](cycle32.md) costs at most a factor w extra. The payload length is bounded by w poly(V_w)=o(q) for k large and fits in the high device area. The header and padding are fixed. Replacing the payload requires recomputing a legal table, polynomial time in q per actual call.

The fixed multitape trial counts n and reads bin(q). It can count the latter's length with an amortized linear binary scan and compute the relevant interval end using t and w. The size and word-count arithmetic on O(log(w+2)+log V_t) bits takes poly(log(w+2),V_t) steps, bounded by O((w+1) poly(V_t)). Add addresses on w-bit strips and pay O(w) per full fresh lookup. Calculating sizes through the current interval is also within the bound. The seed is computed from private rows and one functional, without ever reading test descriptions. Including counting, decoding, framing and the weight for all messages, the left side of the [R12a](cycle12.md) inequality is at most n polylog(n+2) poly(V_t), since w≤4n. Taking k larger than twice the polynomial degree gives o(n²/(log n log log n)). Hence an acceptable tried seed contradicts a verified actual failure at the inclusive deadline. There is no assumption of free native preprocessing, unbounded lookups or altered tapes.

At fixed d,c,k every test has at most ∑_{i≤d} binom(p,i) distinct coefficients. Preserving and verifying them, running the responder and labeling rule on the polynomial transcript and issuing all calls are polynomial provided the rule has polynomial work in the size of the current query and earlier raw calls, as in PI-31. If allowed recursive inputs of its own previous reports, canonical coefficient lists, seeds and slot indices still give a fixed polynomial bound. No solver outside this accounting is needed.

From atg the following finite control evaluates the worst count for all 340 lists of up to four intervals with capacities from one to four. Expected and observed output is `R38 epoch counts 340`. This tests the recurrence only. The two inherited checks `python3 -B results/R/cycle36.py` and `python3 -B results/R/cycle12.py | diff - results/R/cycle12.json` also passed.

```sh
python3 -B - <<'PY'
from itertools import product
from functools import lru_cache
cases=0
for h in range(1,5):
 for sizes in product(range(1,5),repeat=h):
  @lru_cache(None)
  def moves(a):
   return 1+max((moves(a[:e]+(x+1,)+(0,)*(h-e-1))
                 for e,x in enumerate(a) if x<sizes[e]),default=0)
  z=1
  for u in sizes:z*=u+1
  assert moves((0,)*h)==z
  cases+=1
print('R38 epoch counts',cases)
PY
```

These results concern the smaller schedules and remain separate from the dense Θ(m²) horizon of R36. They give no independence claim. A next falsifiable test is whether a reporting rule on actual verified calls can certify one of the listed low-degree branches without seeing a decomposition of the selector.
