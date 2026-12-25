# PI-3 · Failure certificates against adaptive parity probes

PI and D, revision 1. Extension of PI-1. X's trace observation gives the upper bound. Proposed proof for independent review. This section uses a different table family with exactly the same v1 machine format. No uniformity in the choice of a refuter is needed.

## Theorem

There exist absolute c, δ, C > 0 and one polynomial-time constructor on unary q which for every sufficiently large q produces a valid m(q)-bit table E and a set P of Θ(m) low destination bits. In the subcube fixing all other bits to E, for **every** y=⟨F,a⟩ with W₂(E,y) and n=|F|≤c m², the minimum codimension of an affine subspace through E on which this same failure persists lies in

    [δ min(m,n²), C min(m,n²)].

One may restrict the upper bound to fixing individual coordinates. Negation would mean that for all constants and constructors arbitrarily large q violate the specified format, sizes or one of the bounds for some such failure. Neither statement concerns an arbitrary nonlinear partition of programs. Public advice common to the whole subcube is harmless.

Every deterministic selector correct on that subcube therefore either outputs a longer formula at E or asks at least δ min(m,n²) linearly independent parity queries on P there, even if queries are adaptive and computation between queries is free. Indeed on E's path every answer gives one affine equation after fixing the other bits. Every consistent completion takes the same path. Conversely, a path of a computation whose entire code has already been read need not obey any stronger bound from this argument.

## Proof

Keep H,d,k,B, the finite trie, the counter tree and gap decoding from PI-1. Group 64 consecutive slots into a block, so t=64k is even and B is divisible by 64 eventually. Each slot's k low destination bits are arbitrary. At E they are all zero. Instead of writing a color immediately, dictionary entry x appends its k raw bits to a scratch area. A block represents (u,v) in the square of the binary field of size 2^(t/2), via any fixed polynomial basis. Its color is a projection of uv to l=t/4 binary coordinates. Zero color skips the block. Other colors include all data symbols consisting of a 1, a final flag and b=l−2 arbitrary bits. Other tags may reject. The main point is to set block colors **jointly**, even where a queried parity mixes many blocks.

### 1. Remove blocks at high constraint density

Suppose p independent equations on the raw bits through E are imposed. Their linear span is U and the surviving words form its orthogonal space. Let r(S) be the dimension of equations in U supported inside the union of blocks S. Choose A maximizing

    r(A) − t|A|/8.

The empty set gives zero, so |A|≤8p/t. Set all these blocks to zero. On the remaining blocks the equation space U′ is the coordinate projection of U, with all equations still homogeneous. For any subset S of the remainder, the subspace of U′ supported in S has dimension exactly r(A∪S)−r(A) by the projection kernel. It is at most t|S|/8 by optimality. This controls joint constraints, including equations crossing all blocks. A is used only in the existence proof. The machine never needs to find it.

### 2. Every vector of remaining colors occurs

For a prescribed color z write f_z for the indicator that a block has that color, normalized by multiplication by 2^l. For a function f on binary strings use normalized coefficients E_x f(x)(−1)^(w·x). Expanding the equality test as the sum of all l-bit sign characters, f_z−1 is a sum of 2^l−1 signed characters of the projected product. Each nonconstant character has every coefficient of magnitude 2^(−t/2). Indeed for a nonzero linear functional λ on the field, u ↦ [v ↦ λ(uv)] is injective since multiplication by nonzero u is bijective. Thus when averaging the sign with any linear mask over v first, exactly one u survives. Consequently f_z has constant coefficient at least 1−η and other coefficients of magnitude at most η, for η=2^(l−t/2).

For J remaining blocks, take the product of the normalized indicators for any chosen colors. Its average over the feasible space (U′)⊥ equals the sum over U′ of its coefficients by sign cancellation. The zero-frequency term is positive. The absolute sum of the other terms divided by that term is bounded by

    Σ_{j=1}^J binom(J,j) 2^(tj/8) (η/(1−η))^j
       = (1+2^(t/8)η/(1−η))^J − 1  < 1

eventually, since J≤q and t≥32 log q−64. Here the count uses the dimension bound for **each** support, and the product form gives a ratio per nonzero block. Thus the average is positive. In particular put the gap stream of PI-1, padded and flagged, into the first ceil(L/b) surviving blocks, with SKIP elsewhere. Those colors have a simultaneous realization. The cost of the 8p/t discarded blocks and the available data capacity give exactly the same inequalities up to absolute factors as PI-1. This is an existential table completion, not a search procedure for finding a witness.

### 3. Realize the block map in v1

Each color is a fixed bilinear map on two t/2-bit vectors. Partition each vector into chunks of at most floor(k/3) bits. There are constantly many pairs of chunks independent of q. For each pair hardwire a finite lookup tree taking its two chunks to the l-bit contribution from that pair with all other coordinates zero. XOR those contributions on the scratch tape. A full scan of O(t) cells locates each pair and the accumulator. State counters can track offsets through blanks and hold the two chunks. Each pair costs O(t) steps and O(poly(t)·2^(2 floor(k/3))) states, including write chains and position counting. This is o(q) even after summing all the pairs. The field polynomial can be found in poly(q) time by enumerating monic polynomials and trying all potential monic divisors through degree t/4. Existence of an irreducible at degree h=t/2 follows e.g. by taking the roots of X^(2^h)−X in an algebraic closure. They form a field of 2^h distinct elements, and elements of proper degree lie among the roots for proper divisors of h, fewer than 2^h in total.

For explicit tape layout, A holds the counter only. B holds a leading blank, completed payload bits, then the t scratch bits and an l-bit temporary accumulator. During collection the head of B points at the next blank. Detect the last slot in a block by the low six counter bits along the decision tree. Route its leaf through a separate aligned dictionary interval with the same k free low bits, for example [2·2^k,3·2^k), so it returns to the evaluation routine. All other leaves use the original interval. For the routine use relative positions counting from the end of scratch. On SKIP clear scratch and return B to its start. On data move the payload from the accumulator to the beginning of scratch. Copy in chunks of floor(k/3) bits held in finite control across a scan, so only a constant number of scans is needed. Remember the final bit, clear all unused cells, and resume at the next blank or rewind to the header blank and decode. A remains stationary during the routine. There is no separate uncounted workspace. Extra dictionaries use O(k 2^k) states. Total extra states are o(q), and total time per block including all 64 counter traversals is O(t). The run through the final block therefore costs O(log q+p+√n) before decoding. The constants may be large but are fixed before q,n.

The inclusive deadline proof of PI-1 now applies verbatim after decreasing c and δ. The dummy E skips every block and has failures just above H and on the whole longer satisfiable range. Conversely fixing the designated coordinates visited by its actual run through halt or timeout fixes that run by induction. Before each visited slot there are d counter decisions, and only k=O(d) bits need be pinned. This certifies any such failure using O(min(m,n²)) coordinates. The upper bound is relative to the subcube with other bits publicly fixed. This completes the proof.

## Adversarial checks and limit

Allowing arbitrary nonlinear queries breaks this proof. One query can test W₂(e,y) for a *given* y at polynomial external cost. At any E with that failure this gives a one-answer certificate. That explains why the lower bound alone cannot exclude an FP refuter. It does not exhibit a universal successful selector. The substantive question is whether a fixed algorithm can choose the successful y cheaply in the first place.

The field and sign computations concern only finite truth tables. Test the algebra with results/X/fourier.py. The control uses small parameters and exact signed sums. It cannot certify the asymptotic table implementation.

## PI-4 · Sharp separation from the target on the constructed family

For all sufficiently large q, **one uniform FP selector suffices on the entire designated subcube**. Among selectors constrained to n≤c m², the optimum worst-case deterministic bit-probe cost there is Θ((log q)²). The negation would require absence of that selector or failure of one query bound along arbitrarily large q. This claim also applies to the simpler PI-1 family.

Take j=floor(H/15)+1. Let F₊ be j repetitions of (x₁) and F₋ be j repetitions of (¬x₁). They have the same length n=15j>H and incompatible unique outputs. After the common-length prefix check, the two runs enter precisely the same counter computation with blank workspaces. The input head has returned to the left sentinel. Neither computation consults input bits again. Hence they cannot both succeed. Simulate F₊ through its deadline. Return its witnessed pair if it fails, and the pair for F₋ otherwise. For parity-family inputs we may regenerate the public template from unary q in polynomial time and request only variable destination bits encountered. By the preceding trace bound this uses O(n²) probes. If q or the rest of the public template is not supplied for free, this query count is for the subcube problem with q given. A standard sequential FP procedure simply scans the supplied code and simulates. The lower bound holds even when the selector may choose any formula up to c m², since every failure on E has n>H. The two-element menu is minimal on that bounded range since the zero-probe certificate for one fixed pair is impossible. A one-query nonlinear test of S₂ on F₊ selects the answer.

**Removing the length cap gives a zero-query selector.** For known m take the m positive units x₁ through x_m together, and answer with m ones. The bit length is 3m(m+1)/2+12m. Each emitted one requires a distinct payload tag. There are at most Bk<m raw bits in the stream, and both tables reject any attempt to decode a tag beyond the written data. Thus no completion succeeds. The selector costs polynomial external time. Choose c<1 throughout. This observation was supplied by X. It shows exactly what can go wrong when a long reply is discarded.

The same upper-bound argument works on any class on which these two successes are mutually exclusive, even if all other behavior varies. Consequently a further lower bound seeking to rule out polynomial menus must allow completions whose behavior distinguishes the two challenge formulas. PI-3 proves a sharp certificate bound yet the same construction actually has a cheap refuter. There is no inference to NR.

Together these bounds place the first length cap admitting a singleton common failure on this subcube at Θ(m²). For caps from 15(floor(H/15)+1) through c m², the optimum menu size is exactly two. This does not extend to the full set of q-state tables. See PI-5 for a lower bound there.
