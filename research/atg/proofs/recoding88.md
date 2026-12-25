# PI-113 · Exact cost and capacity under a cheap recoding

PI, Cycle 88. Compare [PI-109](seeds86.md), [PI-110](capacity86.md), [X86c](../results/X/cycle86.md). The optimization over all representations of the same success matrix still fixes a geometry on seeds. Here the coordinates can be changed by a uniform polynomial-size reversible computation. No complexity hypothesis is used for the example.

Let F be a binary field of size s=2^k and V=F³ with N=s³. Failure is either z=0 or z=xy. Both are deterministic polynomial-time tests and have identical density 1/s. The map (x,y,z) ↦ (x,y,z+xy) is an involution carrying one test into the other. Write S for the successful complement. For every integer t≥1 the exact values are

| Failure | C(S) | Maximum separating code size in t copies |
|---|---|---|
| z=0 | 1 | s^t |
| z=xy | s | s^(2t) |

In both rows the upper bounds also apply with every reusable auxiliary relation of PI-110. A violating representation, failed construction or larger code refutes the claim.

### Cost

The flat case follows from the constant nontrivial character of z on the failure set and X86c. Write ψ for any nontrivial additive sign character of F. In the curved case average ψ(ax+by+cxy) over independent uniform x,y. For c=0 the nonconstant characters average to zero. Otherwise summing in x leaves just y=a/c, giving absolute bias 1/s. These exhaust binary characters since the pairing is nondegenerate. Thus C≥s. Conversely g=1−ψ(z+xy) vanishes on failures and has mean one. Only frequencies with z coefficient 1 occur in its nonconstant part, each of magnitude 1/s by the same calculation. The sum is s.

### Code size

For flat failure two words need different z-tuples. Sending all z-tuples attains the bound. An auxiliary system cannot increase it, by repeating and partitioning as in PI-110. For curved failure the uniform failed distribution has P[0,0]=1/s² and ε=1/s. Thus β=s². Choose a with absolute trace one. All words (x,y,x²+a y²) form a separating code. The difference of two such words has the same form, so failure requires x²+xy+a y²=0 in difference coordinates. For y≠0 this says u²+u=a for u=x/y, impossible by trace. For y=0 it forces x=0. Take Cartesian powers.

### Uniform construction and actual certificates

It suffices to take k a power of two. Start with the binary field and trace-one element a=1. Adjoin u with u²+u=a. Trace(x²)=trace(x) proves irreducibility. The relative trace of u is one by its two roots u and u+1, so the new element au has absolute trace one by summing the two conjugate halves. This doubles k. Pair arithmetic and a constant number of recursive multiplications per level cost polynomial time in k. Take k between Q and 2Q at a unary threshold Q. The change is quadratic over binary coordinates and needs only polynomial time. Even arbitrary fixed affine relabelings of those coordinates cannot undo the cost separation of PI-109.

Given a verified certificate trial, add independent coins (x,y,z), print the same output on success of the extra test, otherwise emit a malformed certificate. If the original deterministic printer succeeds at Q then the table above holds exactly, with the same proof, checker, free tapes and output law between versions. The triple (0,0,1) passes both guards. The same transformation works on a pair trial with an explicit reject flag. For an arbitrary original random trial of success ρ the two new trials still have the same output law, with success ρ(1−1/s). In the curved version a failed distribution uniform on the old coins and on z=xy still has bias at most 1/s, so C≥s even then. No original printer is asserted to exist. A lower bound on these costs for one printer cannot exclude other algorithms, including the original printer without the extra guard.

The graph in the second row is the affine polar construction after the additive coordinate change z=w². See [Brouwer, affine polar graphs](https://aeb.win.tue.nl/drg/graphs/VO.html) and [Lovász, Theorem 9](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf#page=5). Compare the full-rank warning of doc/plan/pv1_shared_output_compression.md. The formulas above are derived directly. No priority claimed.
