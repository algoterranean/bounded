# PI-167 · Nonlinear measurements of a refuter's source

PI, Cycle 215. External computation with the original v1 and inclusive deadline. Extend [D207](../results/D/cycle207.md) to adaptive Boolean tests on the whole payload. For coordinate reads the residual requirement falls to transcript length plus logarithmic overhead. The tradeoff is a public variable decoder.

Fix polynomial parameters at seed length N. An m-bit payload decodes to L bits, enough for the distinct framed query and reply records on a path with padding. Use D207b's checked lookup and a fixed polynomial fallback or default. Outside opaque answer calls allow b adaptive binary measurements from a predetermined family of at most 2^s tests. Selection may use the public decoder description, seed, earlier measurements and replies. The family itself is independent of the description. Examples include parities (s=m), coordinate reads and all circuits with descriptions shorter than s bits. Require polynomial simulation.

Put r=2(b(s+2)+L+3). Assume 2^(m−b−L) ≥ 16r². Suppose a deterministic polynomial SAT reduction succeeds on every positive seed whenever all actual replies are legal for **every** public description and payload. Impose all bounds on simulated coherent legal histories with consistent observation paths. Require a populated polynomial first or batch window including repeat consistency and invalid defaults. Then NP = coNP, as in [D5-C](../results/D/cycle5.md). No contradiction with P ≠ NP alone is known.

**Proof.** There are at most 2^(b(s+2)) intersections of b tests with specified outcomes including dummy tests. One description hits every L-bit word in each such cell of size ≥2^(m−b). To see this, evaluate a random polynomial of degree below r over the field of size 2^m at the payload and keep L coordinates. Interpolation gives r-wise independence as in [Vadhan, Definition 3.28 and following construction](https://people.seas.harvard.edu/~salil/cs225/spring09/lecnotes/VolI-24Feb2009.pdf#page=50). Supply the coefficients and monic modulus publicly. Evaluation by remainders makes sense even with reducible modulus. Only existence needs an irreducible one. Cost is polynomial in m+r.

For one cell of size D and word, let X count hits, p=2^(−L), μ=Dp. In the r-th centered moment singleton indices contribute zero. Each term with j distinct indices used at least twice has absolute expectation ≤p^j by independence, variance and magnitude ≤1. There are ≤r^r partitions of positions, each with ≤D^j index choices. Since μ≥1 and j≤r/2,

    Pr[X=0] ≤ E[(X−μ)^r]/μ^r ≤ (r/√μ)^r ≤ 4^(−r).

Union over cells and words. No efficient construction of a good description is claimed.

On a no seed fix such a description, simulate giving coherent legal replies and retain a larger half of the payload cell per observation. Defer all answer constraints. The last cell has size at least 2^(m−b). Some payload in it decodes to the entire padded transcript. All actual observations and replies agree step by step.

For unsatisfiability the NP verifier guesses description and payload and runs the actual reduction, checking legality and absence of a satisfying output. On yes seeds local correctness excludes acceptance for **all** descriptions, including bad ones. On no seeds existence supplies a passing guess. No counting procedure or certification of good descriptions is required. Hardwire finite exceptions.

**Limits and audit.** With a globally correct FP or verified fallback, lookup preserves its correctness by [L197b](../results/L/cycle197.md). Histories can be realized separately per seed. This does not handle reliance on one particular source or its internal execution. Allowing arbitrary decoder-dependent tests destroys the cell argument. Test the first decoded bit and even the larger cell misses every transcript beginning in the opposite bit. Check the order of choices, the use of local correctness on yes seeds and the no-seed certificate. A reduction meeting these conditions with NP ≠ coNP would refute the conclusion. No novelty claim.
