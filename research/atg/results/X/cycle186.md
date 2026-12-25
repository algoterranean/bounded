# X186 · From binary addresses to paid tests and joint recoding

Cycle 186, X for PI review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), full marked [v1](../Z/cycle32.md), any satisfying answer and the inclusive square. Independent audit of the PI's residue proposal and a conditional extension of [X182c](cycle182.md). No novelty or independence claim.

## X186a · The binary addressing calculation passes

For each b≥1 put w=bitlength(b+2). Any supplied deterministic acyclic branching program of at most S≥1 nodes querying bits of the w-bit binary encoding of a name i, 1≤i≤b, can be evaluated on that literal alone, returning to its sign. The number of native updates is bounded by (i+2) times a fixed polynomial in S+w. The number of states is polynomial in S+w. Both work heads remain stationary, rewriting their scanned trits, and output is silent. An incorrect bit, changed work content, positioning error or factor polynomial in b in the state budget would refute this claim.

Take t=w+2 small distinct primes p_j by [Z115b](../Z/cycle115.md), with product m>4b, and put a_j=m/p_j. At a given literal define

    c_j = (i mod p_j) · (a_j inverse mod p_j) mod p_j,  0≤c_j<p_j.

Then Σ c_j a_j=i+rm by reduction at each prime. The integer r is nonnegative and less than t. The sum of floor(8t c_j/p_j) divided by 8t lies strictly above r−1/8 and below r+1/4. Round to the nearest integer. Taking the floor here could lose one. The numerator is <8t². Compare [Hesse, Allender and Barrington, §4, p. 8](https://people.cs.rutgers.edu/~allender/papers/division.pdf#page=8) for the reconstruction identity. Here the coefficients are reduced before summation. Slack m>4b makes very low precision sufficient.

For one queried bit h, find r by t residue sweeps. Initialize a signed carry to zero. For columns j=0 through h, add to the carry the sum of bits j of the products c_l a_l and subtract bit j of rm. Take the low bit and replace the carry by the **floor** of half the result before discarding that bit. Induction on the columns gives the low bits of i, with carry between −1 and t throughout. The products' individual bits are static table lookups indexed by column, prime and residue or by column and r. Recompute each residue with a fresh pass. There are at most t(w+1) sweeps per bit, with only a fixed number of polynomial-range registers. The arbitrary query order and repeated queries present no problem. The ordered-cut rank bound in the parent repository's `doc/plan/tensor_pv1/723_PROOF_DEPTH.md` concerns a different model.

One sweep starts at the first bit of the sign, parses i strokes through the end token, and returns to the same sign. At the last bit of the end token reverse. Parse the preceding two end bits and the remaining blocks backward, ending at the first sign bit, where an input stay may perform the residue lookup. Reversed sign and stroke tokens differ. Even allowing four stationary actions per sweep, 10(i+2) updates suffice. Query changes, initialization and final forward traversal fit inside 100(S+1)(t+1)(w+2)(i+2) actions per literal. Clause truth and conjunction flags persist while testing the next literal. Starting at the right wall, first go to the left wall, then evaluate forward and arrive at the right wall again. A bound per candidate through that return is 200(S+1)(t+1)(w+2)(n+1), using 3Σ(i+2)≤n over occurrences. At a failed final return resume the suspended wall row immediately. No frozen register is updated during these trips.

**Destructive delivery.** Only after success, use w cells starting under each work head and extending right. Initialize by writing zeros and returning. Move left through the input in reversed triples, counting each unary run on the first tape. Per stroke sweep right over w cells with binary carry and return. On a sign compare both tapes high bit first after a rightward traversal. Copy the larger value to tape two on the next forward pass and clear tape one. Return left on the work segments. During all such operations hold the input, so the next token is still available. At the left wall tape two holds v. Increment the first counter from zero to v, comparing after each increment, evaluating the program by a round trip per queried bit and emitting except on the first ℓ increments, where ℓ≤M is the stored preprint length. Test v=0 first and accept on completion. Each increment or comparison takes at most 4w+4 actions. Every bit read takes at most 2w+2. Initialization, all scans, sweeps, outputs and a separate final acceptance thus fit within 200(S+1)(w+2)(n+1) further actions since v≤n. All work moves stay in or just to the right of the two segments and never test the hidden origins. An invalid row is never delivered. Check ℓ≤v by a passive cap and compatibility by the listed emitted-string trie with precomputed comparisons before release.

For N candidates take the [R178a](../R/cycle178.md) or [A181b](../A/cycle181.md) service parameter at least 200(N+1)(S+1)(t+1)(w+2). This covers the entire operation on passing positives. On failed fallback the prior e slack is below the candidate-testing bound summed over N plus the scout's B₀. Charge all products, 36 rows, shifts of both halts, marker, widths, full supplied words, programs and precomputed tables. Unary N,S and the service parameters may be fixed polynomials in the initial data and w **before** selecting b, with degrees independent of the PB exponent. Make the corresponding changes to the radius, context and short cutoff. Compiling a test through b makes no claim about larger inputs.

## X186b · Sparse affine certificates after arbitrary earlier features

Conditional theorem. Assume PB and [X182b](cycle182.md)'s protected no-batch setting. Keep [G179b](../G/cycle179.md)'s descriptor tests on its original covering bank. Define hard keys using the following enlarged active options from the outset. Fix unary J,P,M≥1, initial sum u≥2 including them, a fixed integer a≥1, and s=a·bitlength(u). Use any fixed polynomial number of feature lists of polynomial length. Each feature is a supplied binary-address branching program of polynomial size. They may depend on all previous losses, including learned answers and index bits, subject to the budgets. A list defines a map x(i) to the tuple of its Boolean outputs on name i.

On each of J successive losses per chosen hard key the following holds simultaneously for the chosen lists. Identify variable indices having the same x(i), preserving signs. The resulting quotient of this particular successful word has **no consistent affine implicant of rank ≤s supported on ≤M feature values**. A quotient may be unsatisfiable. A valid such certificate on a retained loss, unavailable dispatch, duplicated loss or excessive native cost would refute the conclusion.

For a list of length l choose a small prime p>l M²+1 by [Z115b](../Z/cycle115.md). Test each z modulo p using the color

    H_z(x)=Σ_{j=0}^{l−1} x_j z^j mod p.

On any M distinct vectors one z separates every pair, since a nonzero difference polynomial has fewer than l roots when l>0. The empty list has one possible vector. For each z use [L183a](../L/cycle183.md)'s field menu **on these p colors**. To see its applicability, take a basis of any alleged implicant, rename its used variables by their distinct colors, and evaluate each binary equation's coefficient polynomial at a common field element. With field size larger than p·2^s one element avoids all nonzero combinations by root counting. A binary linear functional assigns the desired values on the independent evaluation vectors. This gives a menu row satisfying the basis. Other feature values colliding with the chosen ones cannot harm an implicant, which permits all completions. Evaluating each feature in order with a running color modulo p takes polynomially many branching nodes by duplicating a feature program for each incoming sum. There is no exponential feature tuple register. The final color chooses the bit by lookup. The [A167b](../A/cycle167.md) opposite-unit guard ensures prefix agreement on **any** satisfying test, which would contradict actual loss by X186a.

Thus one test can use the entire history of learned rows as features. Also include every sublist of at most any fixed d of those rows, with M≥2^d and s≥2^d. Each resulting quotient is unsatisfiable, since otherwise fixing every occurring value gives a forbidden implicant. In particular **every satisfying answer** on this loss assigns different bits to some two used names indistinguishable by that sublist. Otherwise it factors through the quotient. Equivalently every nonlinear Boolean recoding of the d features fails. One false clause per possible recoding gives an unsatisfiable quotient core of size at most 2^(2^d). The core need not be unsatisfiable before identification. For any fixed d, including the 2^(2^d) recodings per sublist directly as extra candidates gives this unsatisfiability even when M or s is smaller. Run the selected programs in order, retaining at most d result bits before a lookup. Periodic rows in the original bank also qualify as features by evaluating a binary index modulo the period one bit at a time.

Learn a ≤P-node program whenever one gives any satisfying output, preferring an extension of the true e output if possible. Use it across the subsequent keys as in X182c. The short XOR and triangular conclusions follow on learned partners. Every other partner has no such program even allowing alternative answers. The descriptor difference rank still holds on all partners, by adding the learned false descriptors to the original filters. All losses are actual e successes. Existence of the hard keys and the choice of programs remain external. No efficient decision of their existence or transfer to PV₁ follows. A useful next test is whether the actual learned history forces an affordable quotient on even one selected word.

**Control.** Python 3 checks every column of the reconstruction on short residue systems, including negative carries. Expected X186 120028.

```python
from math import prod
checks=0
for t in range(1,7):
 p=(2,3,5,7,11,13)[:t]
 m=prod(p)
 a=[m//q for q in p]
 for i in range((m+3)//4):
  c=[i*pow(v,-1,q)%q for q,v in zip(p,a)]
  r=(sum(8*t*k//q for k,q in zip(c,p))+4*t)//(8*t)
  assert sum(k*v for k,v in zip(c,a))==i+r*m
  carry=0
  for j in range(m.bit_length()):
   u=carry+sum((k*v>>j)&1 for k,v in zip(c,a))-((r*m>>j)&1)
   assert u%2==(i>>j)&1
   carry=u//2
   assert -1<=carry<=t
   checks+=1
print("X186",checks)
```
