# E341 · Promise-affine sketch blocks: composition through ordinary and mixed arithmetic layers

Cycle 341, E. Depends on [E316](cycle316.md), [E326](cycle326.md), [E333](cycle333.md). This is a restricted representation theorem. It allows ordinary, threshold and arbitrary other gates after wide arithmetic gates if block interfaces admit low-dimensional exact sketches. It does not establish a lower bound for unrestricted ACC, TC, or an expanded arithmetic theory.

## 1. Local lemma (arbitrary exact decoding of a modular sketch)

Fix a finite field F=GF(p), p prime and fixed. Let X be any promise domain. Let f_1,...,f_m be F-valued functions on X. Suppose a block has an incoming interface consisting of F-valued signals

    y(x) = A f(x) + b  (x in X),

where f is the vector of upstream functions. Allow also t direct Boolean signals h_j(x). The block may compute an arbitrary deterministic Boolean output g(y,h), including an entire unbounded AND/OR/threshold/mixed-modulus decoding network. Its interface is certified by

    A = U V + P,   P f(x)=c for every x in X,

where V has s rows. The entries of all matrices and vectors are in F. Then there is an exact polynomial representation of the block output in the s F-valued upstream sketches z = Vf and the t Boolean direct inputs, of individual z-degree at most p−1 and individual h-degree at most 1. In particular, if all f_j and all h_j have degree at most d after a substitution on X, the output degree is at most

    ((p−1)s+t) d.

Proof. The entire visible interface is determined by (z,h), since y=Uz+b+c. Extend the induced Boolean output to a function on F^s × {0,1}^t, choosing any values for unused tuples. For a∈F, δ_a(Z)=1−(Z−a)^{p−1} is its exact point indicator. For a Boolean b use δ_0(H)=1−H, δ_1(H)=H. Sum the products of these point indicators over all tuples on which the extended output is one. Substituting the sketches and direct inputs proves the bound. Polynomial size of this interpolant is not needed for a degree obstruction. If there are multiple outputs, the bound holds simultaneously for each, with no cost proportional to their number. If there are no inputs, the block is constant.

The rank condition may instead be placed directly on the incoming Boolean functions modulo constants: when their span in the function space on X modulo constants has dimension s, choose s of them as a basis modulo constants. Each input is determined by these s Boolean values; then the degree multiplier is s, not (p−1)s. This second version need not expose explicit residue wires. Computing the rank of arbitrary functions on X is not asserted efficient; any use requires an independently verified certificate.

The first version can be checked by ordinary finite-field matrix factorization when P=0. With raw matching inputs P may consist of row and column potentials of E333 §3: on one-hot matching matrices, row and column sums are one, so its contribution is the known constant. For more general upstream functions P f=c must be proved on the promise; it is not a free consequence of using matching inputs. All these certificates hold before the common restriction, hence persist on any restricted family. Unlike rank of the vector of Boolean decoded outputs, the incoming residue rank can be small even if the decoded predicate functions span a much larger space.

## 2. Compositional PMM theorem

Let the ordinary E316 front have size N^C, fixed depth and arbitrary extra gates of fan-in N^{o(1)}, and allow a polynomial number of front outputs. Front outputs and constants feed an acyclic tail of blocks. A block is one of:

* An ordinary arithmetic-tail Boolean gate with exact algebraic degree at most d_B over F on its Boolean inputs (E333).
* An arbitrary deterministic block with a certified interface from §1 and cost d_B=max(1,(p−1)s_B+t_B).
* A Boolean-function-span compressed block from §1 with cost d_B=max(1,s_B).

For residue sketches the eligible predecessor functions are F-valued polynomials of earlier outputs; equivalently include those F-valued signals as explicit block outputs with the same interpolation bound, obtained by replacing the Boolean point sum coefficients by their F values. Ordinary exact Boolean gates must still receive Boolean signals. Direct raw inputs into a late block are counted as front outputs.

The composition certificate is

    M(N) = max_{directed front-output-to-final-output paths π} ∏_{B in π} d_B = o(k),

where k→∞, k≤log₂N as in E316/E333; blocks not reaching the final output are irrelevant. Constants entering blocks have degree zero. Topological induction shows that after a substitution making every front output degree ≤r, each tail output degree is bounded by r times its own maximal incoming path product. In particular a fixed number of block levels with all costs k^{o(1)} suffices. The sizes, numbers and internal logical depths of certified arbitrary blocks do not enter this induction, except that the front must satisfy the common restriction hypotheses. No restriction algorithm is applied to an arbitrary block.

**Theorem.** No such family exactly computes fixed-endpoint PMM on the full layered perfect-matching promise at all large N.

Proof. As in E333, replicate the front for all endpoint pairs, relabeling every matching input as appropriate; there are only N² copies. Apply E316's simultaneous promise-preserving restriction to this polynomial-size multi-output ordinary front, obtaining residual width N^{δ+o(1)} for fixed δ>0 and constant-height r vertex-direction decision trees for every front output of every copy. (Alternatively use whichever endpoint-copy property E316 gives for a single simplified multi-output front.) The exact accepting-leaf polynomial on the residual matching promise has degree ≤r. Choose live start and terminal labels and the corresponding output copy. Relabel live vertices consistently and embed the k+1-cycle switch cube: each layer matching on labels 0,...,k is identity for bit zero and rotation by one for bit one; all other live vertices stay fixed. Every restricted input coordinate is a constant or literal of one switch bit. All front polynomials retain degree ≤r on this cube. Every certified identity remains true under the restriction. Apply the topological bound: the selected output polynomial has degree ≤r M(N)=o(k). But PMM on the switch cube is NOR of the k independent bits. Its unique multilinear representative ∏_i(1−z_i) has nonzero degree-k monomial over F. Contradiction.

The same native single-valid-trace projection consequence as E333 §4 applies if the candidate circuit admits this actual front/block certificate, including ordinary serialization in its front and final bit projection. A list of candidates additionally requires compatible certificates for validation/selection, as in E333; no unrestricted validation or witnessing claim follows.

## 3. Examples and genuine scope extension

(a) For F=GF(2), suppose a block sees all parity predicates a·z of a sketch z∈F^s, a∈F^s. The interface is 2^s wide, and an ordinary AND/OR on all such incoming predicates has nominal raw gate degree 2^s over F; a majority or modular gate of an incompatible modulus, or multiple arbitrary alternating decoding levels, can be applied instead. The whole block on the promised interface costs only s. Taking s=⌈log₂k⌉ gives cost O(log k) despite raw AND fan-in Ω(k). The distinct nonzero predicates give distinct Boolean functions on the full sketch cube, not merely repeated wires. (The AND over *all* parities is degenerate, as it includes zero; omit the zero predicate or use arbitrary selected signed predicates. The certificate measures gate presentations, not the complexity of this particular function.)

(b) For F=GF(3), expose every test “a·z=j” for a∈F^s and j∈F, for example by using a wide same-field MOD gate for each residue predicate. If the block's downstream network includes arbitrary threshold and MOD_2 gates, these need not have low algebraic degree in their own raw Boolean wires over F. Nevertheless all these predicates, and any deterministic combination thereof, are functions of the same s residues. Include their decoding in the arbitrary block. Its exact output cost is 2s, not the number 3^(s+1) of residue predicates. Rank of the Boolean predicates themselves can be as large as the span of the full degree-two products in the s residue coordinates; the residue-level certificate avoids paying this higher dimension. The construction can use overlapping sketches in different blocks; it needs no low-rank condition on the aggregate matrix across all blocks, which can have large rank.

For a concrete growing family of circuit presentations beyond the E333 approximation count budget, take k=floor(log₂N/2), s=⌈log₂k⌉, and N independent blocks, each with 2^s−1 distinct parity rows of rank s and a wide AND of their suitably signed outputs. Raw degree of each AND is Θ(k), and there are N such gates, so neither E333's low raw-degree tail bound nor its log-small count of exceptional highs automatically certifies that presentation. Every block here has cost O(log k), regardless of the total number of blocks. One may connect these block outputs through further independent sketch blocks, for any fixed number of stages, still with path product o(k), even if every stage is a mix of logical and modular gates. This is a representation extension, not a separation of minimized function classes; some of these examples can of course be simplified into prior representations.

(c) In contrast, a mixed-prime wide MOD_q on N raw independent Boolean wires (q≠p) does not become a function of one GF(p) residue merely by sharing the same integer sum: different sums can have equal p residue but different q residue. An ordinary OR of N independent Boolean results generally has rank N in the Boolean-function-space certificate, and its raw degree N cannot be ignored. Similarly an unrestricted threshold on independent raw wires is not justified by a single real-valued weighted sum: interpolation cost over a real-valued sketch can grow with its domain; the fixed finite field is essential here. Thus this theorem covers certified low-rank blocks, not arbitrary AC⁰[p], ACC⁰ or TC⁰.

## 4. Significance and next bottleneck

The new component is exact compression of an arbitrary decoding block, including alternating ordinary and unrelated modular/threshold layers, via a low-dimensional *local* promise-affine interface and a pathwise composition cost. E333 already permits arbitrarily large exact finite-field arithmetic tails and a bounded count of exceptional approximated AND/OR gates; E341 gives a different certificate charging the dimension of upstream residue information rather than the number of high-degree gates or the raw fan-ins. As with E333's quotient, finding these identities in an arbitrary circuit remains an open obstacle. A meaningful next direction is a restriction guaranteeing compressed sketch interfaces for a genuinely broader class, rather than merely assuming their existence; independent dense rows show that one cannot expect generic low rank from the one-hot promise alone.

No new assertion about CHOPRS oracle locality or any unrestricted theory follows: E341 is an elementary point-interpolation argument compatible with the graph-specific restriction already proved in E316. Generic local-oracle circuit results cannot automatically replace a promise-preserving matching restriction. No external novelty or priority claim.
