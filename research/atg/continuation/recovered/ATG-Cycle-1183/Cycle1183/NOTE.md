# ATG Cycle 1183 — calibration and hardness obstruction for iterated witness continuity

## Summary
C1182's IC is a conditional route to independence of the canonical two-sided SAT decision statement D from PV1 (under P != NP). Its QBF analogue reaches T2. This cycle strengthens the tests of plausibility, not the unconditional independence conclusion.

Fix a reasonable universal machine. Kt(z)=min_p (|p|+ceil(log2(runtime(p)+2))) for actual outputs. M(b) is the maximum, over satisfiable CNFs F of Kt(F)<=b, of the minimum Kt(w) over satisfying witnesses. Take G(b)=max(2b+2,M(b)+1), which is monotone. IC says for every fixed k, arbitrarily large b satisfy G^k(b)<=2^b/k.

## 1. Exact rescaled profile criterion
IC is equivalent to: for every fixed k and every real epsilon>0, arbitrarily large b satisfy G^k(b)<=2^(epsilon b).
Indeed choose j with 2^j >= 1/epsilon. Apply IC at k+j and set b'=G^j(b). By doubling b'>=2^j b and G^k(b')=G^(j+k)(b)<=2^b <=2^(epsilon b'). Conversely take epsilon=1/2 and sufficiently large b. In particular IC implies that for every constant C and epsilon>0, arbitrarily large b satisfy M(t)<=2^(epsilon b) for all integers t in [b,Cb]. Choose j with 2^(j-1)>=C, apply the rescaled property with k=j, and use monotonicity: M(t)<G(t)<=G^j(b).
Thus IC forces very favorable windows for succinct search, not just isolated low-complexity witnesses.

The criterion is stable under ordinary fixed linear changes of profile scale. For monotone G,H both doubling, if H(x)<=C G(Cx+C)+C then H(x)<=G^r(x) for a fixed r on sufficiently positive x, since fixed powers of the doubling map absorb constants. Then H^k(b)<=G^(rk)(b) by induction; reverse domination gives equivalence. Consequently the criterion does not hinge on an arbitrary constant-factor machine encoding.

## 2. A standard-style hardness obstruction, independent of random OWF arguments
Suppose there is A in P and epsilon>0 such that for every sufficiently large integer n there is some n-bit word in A, but every such word has Kt(w)>n^epsilon. This hypothesis appears in Allender's *When Worlds Collide*, Theorem 4 (its P, NP and AC0 variants are equivalent). We use only the P version.

For each n take the uniformly constructed Cook-Levin CNF F_n asserting that an n-bit x is accepted by A's fixed polynomial-time decider. Its length is poly(n); genuine SAT witnesses yield an accepted n-bit word by a fixed polynomial-time projection. A program hardwiring binary n and constructing F_n in poly(n) time has Kt(F_n)<=C log2(n+2). Given a witness description, that description plus the binary n and polynomial-time projection has Kt(x)<=C'(Kt(w)+log(n+2)+1). Therefore min Kt(w) >= c n^epsilon - O(log n). For every sufficiently large b choose n=floor(2^(b/(2C))) to obtain M(b)>=2^(delta b) for some fixed delta>0 (decrease delta to absorb constants). Hence G^2(b)>=2^(delta 2^(delta b))>2^b eventually. IC fails already at depth two.

Equivalently, IC implies that for every P language with nonempty slices at every sufficiently large length and every epsilon>0, infinitely many lengths have an accepted word with Kt <= n^epsilon. This is a concrete conflict with explicit almost-everywhere succinct-witness hardness, not merely random cryptographic inversion. It does not follow from P != NP or ordinary OWFs that such a language exists. Allender notes the global easy-witness condition is at odds with a standard expectation of very hard NEXP search; the precise almost-everywhere form here is stronger than an unrestricted worst-case lower bound. No claim that the usual NEXP != EXP conjecture itself excludes IC.

Same obstruction if one has a uniform poly(n)-time sequence of satisfiable CNFs with every satisfying word of Kt >= n^epsilon at each sufficiently large parameter n. Inversion of random outputs does not yield this kind of deterministic construction: the output itself may have high Kt. Do not conflate a short fixed challenge with a randomly sampled hard challenge.

## 3. Upper-bound comparison
Consider the universal NE search relation with input encoding a program p and unary budget 1^b, |p|<=b, and output a witness for the CNF computed by p within 2^b steps, if it halts with satisfiable CNF. This relation has exponential verification and polynomial-overhead input length O(b). A fixed deterministic search machine correct in time 2^(O(N^c)) on arbitrarily large polynomial stretches [m,m^a] of input lengths (for every fixed a) suffices for IC. Pad encodings to a known admissible length O(b), choosing b within a suitably shrunken interval; the returned witness has Kt<=O(b^c) by hardwiring p, b and the actual terminating computation. For any fixed k, the first k applications of G to a suitably chosen lower endpoint of the interval stay within [m,m^a] by choosing a large enough. The final bound is polynomial in b, hence <2^b/k. This does not require a global NEXP=EXP collapse, but remains a strong sparse upper hypothesis. Correctness on every positive input in each window is required; an algorithm that works on one selected instance at each length is insufficient. No decision/search equivalence for E=NE is assumed.

B3 (a fixed polynomial SAT decider correct on arbitrarily large polynomial windows) likewise implies IC: choose a large base m; generate any F of Kt<=b in <=2^b steps, where b is of order log m or a fixed multiple of log m. Use fixed polynomial SAT search self-reduction, padding every query into the robust window, keeping its length between m and poly(m,2^b); for sufficiently broad windows every decision query is correct. The actual procedure takes 2^(O(b)) time and its description has O(b) bits; hence M(b)<=O(b) on logarithmically rescaled windows of arbitrarily large constant ratio. Choose the ratio to cover k fixed linear iterations. This repeats a route already covered by B3; it is not an additional credible hardness-compatible assumption, and B3 itself is incompatible with the C1170 OWF barrier.

## 4. B8 proof-system audit
Primary source: Fleming, Grosser, Pitassi, Robere, *Implicit Proofs* (arXiv:2606.27931v1, Theorem 5.2). It characterizes suitable proof systems by EF-certified reductions to their WrongProof search. It requires polynomial-size own-reflection proofs. A native finite-horizon failure relation is total only with a separate failure-length bound; C1170 exponentially secure OWFs give such bounds for fixed s. No EF-certified reduction from WrongProof to that relation has been constructed. Merely composing actual FP algorithms cannot establish this proof-strength transfer. This remains a concrete research objective for B8.

## 5. Next direction
The C1182 criterion is informative but its absolute positive-witness closure may be incompatible with a natural hard-search conjecture. Prioritize a *non-absolute* FP-closed hull equipped with certified negative information (Paper II), or a proof-theoretic lower bound against an ordinary PV1 proof of fixed-degree L_s. Avoid rebranding upper-bound hypotheses as standard hardness. None of the new observations removes P != NP's need for an additional premise.

## Primary sources
- Eric Allender, *When Worlds Collide: Derandomization, Lower Bounds, and Kolmogorov Complexity*, Theorems 1, 2, 4. https://people.cs.rutgers.edu/~allender/papers/fsttcs01.pdf
- Fortnow and Santhanam, *Robust Simulations and Significant Separations*. https://lance.fortnow.com/papers/files/robust.pdf
- Fleming et al., *Implicit Proofs*, Theorem 5.2. https://arxiv.org/html/2606.27931

Lean file checks elementary iterate algebra and shift/dominance, not Cook-Levin compilation or the model-theoretic implication. Python checks finite synthetic profile examples only.
