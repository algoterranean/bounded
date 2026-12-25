# PI-159 · How much of an affine solution suffices?

Cycles 183–187, PI with G. External finite theorem. Independent projection proof, sharp alteration and controls in [G187a,b](../results/G/cycle187.md). This uses the clause test of [L183b](../results/L/cycle183.md) and residual column bases as in [A47a](../results/A/cycle47.md), here allowing every rank drop. Compare the parent repository's verifier-preserving affine reduction, Lemma 1. No PB, separation, computational model or novelty assumption.

## Exact answer

Let F range over satisfiable CNFs with at most s nontautological clauses, counting repetitions, with no fixed bound on the number of names. Require a consistent binary affine system of rank at most t all of whose solutions verify F. Write τ(F) for the least number of bits one can fix to make every completion a model. Then

    max_F τ(F) = min_{h≥0 integer} (ht + floor(s/2^h)).

Equivalently the value is zero at t=0, s for t≥s, and th+floor(s/2^h) for 1≤t≤s and h=floor(log₂(s/t)). The examples use ordinary unary names with no projected auxiliaries. Either a larger necessary fixing set or a smaller universal bound refutes the theorem.

## Kernel proof

Remove dependent equations from Hx=c. For any h take one column basis among the remaining variables and remove it, h times, allowing empty bases. Let A be their union, |A|≤ht. Sample X uniformly from the affine space. A nontautological clause C is false on a single prescribed pattern on its variables. This pattern is inconsistent with the equations. Elimination therefore gives a combination λH supported on those variables whose right side λc disagrees with that pattern.

If the support lies inside A, the sampled values on A already satisfy C. Otherwise choose j in that support outside A. In each round the column H_j was still available. Represent it by that round's basis. Flipping j and the representing subset is a kernel vector. Its restriction to the names of C in A is nonzero, since λH_j=1 forces at least one contributing basis column in the support. These h restrictions are independent by disjointness. Thus X projects onto a uniform affine space of dimension at least h there. It fails to hit C with probability at most 2^(−h). This works for every choice of bases.

Add one true name from X for each unhit clause. The expected cost is at most th+s/2^h, proving the integer upper bound. Given the system, compute a fixing set by conditional expectations as in G187b. This takes polynomial time in the displayed data at the indicated h. For sharpness when s≥t≥1 take j=floor(s/2^h)−t. Use t−j disjoint blocks of h+1 bits and j of h+2 bits. Impose even parity on each by one ordinary clause per forbidden assignment. This uses (t+j)2^h≤s clauses. Every position must be fixed, since changing it changes parity. The total is t(h+1)+j. For s≤t use s independent units, and for rank zero use the empty conjunction.

## What the machine will use

Before alteration, uniform independent bits on A hit every clause with probability at least

    2^(−δ) max(0,1−s/2^h),    δ=rank H−rank H[outside A].

Indeed the projected solution space has codimension δ by rank-nullity, and conditional on membership the preceding union bound applies. One may restrict to the nontautological clauses throughout. Start with h=bitlength(b+2)+1 for all instances through b. This gives a factor exceeding 1/2 before 2^(−δ).

Every coordinate forced throughout the affine space has its unit vector in the row space, lies in the first basis when h≥1, and contributes an independent projected constraint. There are at most δ such coordinates. Consequently any pre-wall output in the no-batch case of [A167b](../results/A/cycle167.md) has length at most δ. Actual use of these probabilities is in [PI-160](service187.md). No efficient extraction of the input system is assumed.

A density hypothesis alone cannot give this bound. With s disjoint clauses each of width ceil(log₂(2s)), at least half the Boolean cube satisfies the formula by the union bound but τ=s. Compare the different assumptions in the [ECCC report on short implicants](https://eccc.weizmann.ac.il/report/2013/176/). See [controls](../experiments/gates177.py).
