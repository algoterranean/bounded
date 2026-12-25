# PI-115 · The cost obstruction survives local nonlinear recodings

PI, Cycle 90. Assume just the [R12a](../results/R/cycle12.md) table quantifiers. Work on actual verified misses. Take any **fixed uniform** construction reading F in O(n^(2−η)) fixed multitape time, η>0. For each occurring name i in increasing order give a Boolean circuit of polylogarithmic size in n computing its assignment bit from named seed coordinates. Use a fixed bounded-fan-in basis, with shared gates permitted when the listed local descriptions or their expansions obey that bound. Names of coordinates have logarithmic length. F-dependent constants, permutations and arbitrary nonlinear functions of small sets of coordinates are permitted if so described. Assume at least one seed produces a satisfying assignment. Let S be the set of all successful seeds. Then every fixed rational 0<γ<1/3 gives, eventually,

    C(S) ≥ 4 ceil(n^γ),      separating size ≤ (N/(2 ceil(n^γ)))^t

in the notation of [PI-109](seeds86.md) and [PI-110](capacity86.md), including their reusable auxiliary convention. Failure requires one uniform family and infinitely late actual misses with nonempty S and a violating cost or code.

### Reorder by first use

Discard unused coordinates temporarily. A constant map can be tested directly. Order the b remaining coordinates by the first occurring output name touching each, breaking ties by index. If a circuit has at most L input occurrences with L≥1, the circuit of the ith occurring name touches only ranks up to iL. Thus b≤dL, b²=O(n L²). Put u_i equal to the largest rank used by the circuit, with default 1. In particular

    Σ_literal occurrences u_i ≤ L Σ_literal occurrences i ≤ Ln/3.

The second inequality uses the unary cost of each original name, even for repeated occurrences. All these ranks and lists can be found by sorted joins. The reordering is a permutation of independent seed coordinates.

### Recovering a solution

Use [R90b](../results/R/cycle90.md) with b replacing d and H=ceil(n^γ). For each output circuit use the first level j with 2^j≥u_i. For every inner index and level-j key evaluate just this circuit. To obtain its inputs, evaluate the designated subspace polynomials at the canonical outer element for that key. Their values agree for every finer key by the nested-prefix property. Each such evaluation costs polylogarithmic time including the whole local circuit. At most O(Ln) ranks are charged across all occurrences. The sorted clause reduction of R90b now has O(nH³ polylog n) records and logarithmic depth. On success regenerate the winning assignment, check and frame it.

Total time O(n^(2−η)+(nH³+b²H²) polylog n) saves a fixed power below quadratic. Hence every tested seed fails by R12a. Append independent fair bits on unused coordinates **only in the mathematical distribution** and undo the ordering. Every parity involving an unused bit is unbiased and all others retain bias at most 1/(4H). This failed distribution proves both bounds for the full original seed space. No random operation is used on the native tapes.

### Even local maps can change the cost

On 3k bits x,y,z let failure be even parity of z. Its complement has C=1. Apply k disjoint reversible gates z_i ← z_i XOR (x_i AND y_i). Now failure means parity(z)=x·y. Under the uniform failure distribution, characters involving z have zero mean unless the z mask is all ones or all zeros. The latter give zero on every nontrivial input-only mask. In the all-ones case summing over x forces one y, giving absolute bias 2^(−k). Conversely g=1−(−1)^(parity(z)+x·y) has centered Fourier mass 2^k by the same calculation. Thus C=2^k. This is the elementary inner-product sign calculation. Compare [PI-113](recoding88.md). The simultaneous lower bound comes from rerunning the search in each permitted system of coordinates. It would be false to justify it by invariance under these gates.

The restriction to local output descriptions is essential to this time accounting. General proof circuits and arbitrary initial data are not covered.
