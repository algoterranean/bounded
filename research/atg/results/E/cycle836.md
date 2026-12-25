# E836 — Uniform witnessed-refuter time lower bound at small self-codes and growing native degree

Dependencies [Z815](../Z/cycle815.md), [Z820](../Z/cycle820.md), [Z790](../Z/cycle790.md), [PI218 actual literal self-code](../../CAPPED_FULL_SEPARATION_626.md), [E804](cycle804.md), original native [checks.py](../../baseline/Track_A/checks.py). This closes a concrete gap in Z815's final resource discussion: variable k can dominate the very short self-code plus a native all-positive small-input arm, so a uniform refuter with exponent merely linear in k **is** impossible, even if its proof-dependent coefficient is large. The result is a standard actual computation theorem about pair-only refuters, not an asserted lower bound on c_k sufficient for Growth.

## 1. Exact uniform refuter problem

Let R be a fixed ordinary deterministic algorithm. On input any actual valid original native search table P and ordinary k>=2 encoded in binary, it returns a literal pair (F,a) such that original V(F,a) holds and P fails verified acceptance within the actual inclusive Q_k(|F|)=(|F|+2)^k. It need not return the full failing trace, the unary clock or any failure certificate besides its semantic promise. This weaker output contract matters: a lower bound based solely on writing a length-Q_k trace would be trivial for the stronger Z815 output. R can have arbitrary finite runtime depending on these parameters. All claims are about actual standard computations, not uniform internal verification in bounded arithmetic.

We use the exact original two-ternary-work-tape machine with read-only genuine marked raw input, actual hidden work origins, append-only unread output and 36 scan rows per state. The checking assignment supplied by R is never a physical input to the constructed source. R is an ordinary algorithm; its execution can be simulated by the fixed ordinary native interpreter with fixed polynomial overhead as in PI218/Z815. No unit-cost generation of large strings, variable-power instruction, altered clock or arbitrary alphabet speedup is used.

**Theorem.** For every such R, there exist an explicitly uniformly generated family of valid native codes P_k, of actual bit length O_R(log(k+2) loglog(k+4)), and a fixed integer B>=1, such that for every sufficiently large standard k, writing (F_k,a_k)=R(P_k,bin k) and n_k=|F_k|,

    n_k > k^2,
    time_R(P_k,bin k) > (n_k+2)^{k/(2B)}.

In particular the actual runtime has log time = Omega_R(k log k) on this family of extremely short codes. Consequently there is no such R with a uniform time bound

    m^{o(k log(k+2)/loglog(k+4))},
       m=|P|+|bin k|+2,

where the little-o rate depends only on k (ordinary fixed multiplicative constants harmless). In particular no uniform binary-degree refuter running in m^{C(k+1)} for one arbitrary fixed C exists. The result is unconditional: it shows a constraint on any alleged uniformly correct refuter, regardless of how ordinary existence of all failures is justified.

## 2. Explicit small-input arm

A fixed ordinary search algorithm parses the actual native raw CNF exactly. Malformed input rejects. For valid raw F, enumerate all assignments on its r actually occurring distinct positive names, extend them by zero on unused dense names up to the genuine maximum name, and test the original V. Return the first verified word or reject after exhaustion. The empty conjunction returns its genuine empty assignment. No variable contributes an unrepresented symbol: in original v1 unary-name grammar a literal of index i uses 3i+6 bits. Therefore for r distinct names present, there are at least r different literal occurrences whose positive index magnitudes sum to at least r(r+1)/2; hence

    n >= 3r(r+1)/2,    r <= sqrt(2n/3),     max name <= n.

An ordinary fixed algorithm can explicitly build the list of distinct names, enumerate 2^r assignments, fill dense output and test V in time 2^{O(sqrt(n+1))} poly(n+2). Fixed native simulation and literal loading overhead preserves the form

    log2(time) <= C_0 [ sqrt(n+1) + log2(n+log2(k+2)+2) ]

for all n<=k^2, with C_0 fixed after the interpreter and program are selected. This includes computing n, comparing its binary value against k^2, parsing, actual output emission and terminal transition, and the initial loading of the O(log k)-bit parameter. No self-code computation or R execution is needed on this arm. The bound is uniform even n=0 (its actual fixed literal load and empty acceptance cost at most poly(log k), far less than 2^k for large k).

For all n<=k² this logarithmic cost is o(k log2(n+2)) uniformly. Indeed n<=k gives numerator O(sqrt(k+1)+log(k+2)) and denominator at least k, while k<n<=k² gives numerator O(k+log(k+2)) and denominator >=k log2(k+2). Both ratios tend to zero. Thus on every genuine positive raw with n<=k² the small arm halts successfully within the **same actual Q_k(n)** for all sufficiently large k. No fixed-k clock simulation is being used to claim a faster machine: this is a direct actual runtime bound compared to the original deadline. More elaborate bounds can extend the floor to a sufficiently small fixed multiple of k² log² k using the same unary-name count, but the clean k² is enough.

## 3. Exact short self-code and long-input arm

Use PI218's literal self-description rather than a size-free recursion theorem. Fix one program template s (depending on R but not k) which receives its literal own template description and actual binary k, and runs the small-input arm of §2 after examining its raw input F. On the long arm n>k², it computes the exact actual marked native code generated from the literal tuple (s,s,bin k) by the same ordinary static generator C; this is precisely its own code P_k (not an extensionally equal program). Then simulate the one fixed R on (P_k,bin k), obtain the actual literal F*,a*, compare raw F with F* by genuine tape operations, and if equal and V(F*,a*) holds, emit that checked word and halt accept. Otherwise reject. There is no simulated leaf whose output is assumed, and no checking assignment is supplied externally. Since R is hypothesized total on actual valid codes, these ordinary long-arm runs eventually terminate, even if beyond Q_k. The genuine source itself has no built-in Q_k clock and is allowed to run long on an error.

The literal compiler writes the binary parameter and fixed template data to scratch by finite-control writing paths, then enters a fixed universal tape interpreter. It needs one live write state per literal bit plus fixed overhead (the fixed program and interpreter may be large but independent of k), and can use legal identity writes/stays on other tapes/head. It is a standard ordinary native table with q(k)=O_R(log(k+2)) live states, all 36 scan rows included and correct destination widths. Thus exact raw code length q+1+36q[((q+1).bit_length)+12] yields O_R(log(k+2) loglog(k+4)) bits. The code generator can reconstruct its actual table including all unused legal scan rows and framing in polynomial time in that explicit length. Supplying a fixed own template description rather than unknown infinite own text is the literal self-code argument of PI218. The code parameter is binary k, not unary 1^k, and only the latter would have length Theta(k).

For every real long-arm raw F of length n, let t_k be the ordinary actual elapsed runtime of R(P_k,bin k) (including writing its pair). There is one fixed B and fixed C>=1 for all sufficiently large k and all n such that P_k's actual eventual runtime is at most

    C ( n + t_k + log(k+2) + 2 )^B.

This is a direct fixed native simulation bound: polynomial overhead for literal code reconstruction, ordinary R execution, storing its explicitly written words, exact raw comparison, original V check and actual append/terminal; reading/copying the entire raw F if needed costs fixed polynomial in n. R's output lengths are bounded by its actual t_k (up to fixed framing), not assumed free. The native compiler has fixed polynomial overhead in actual simulated operations and explicit lengths, regardless of how rapidly t_k grows. No part of this bound presupposes R's claimed correctness verified by an additional search. The source checks the provided a* in its own raw F on a match.

Now set (F_k,a_k)=R(P_k,bin k); by the hypothesized semantic contract this positive pair is a genuine Q_k failure of the actual P_k. It cannot have n_k<=k² by §2, so enters the long arm, computes exactly the same R pair on the same actual code and matches the actual raw. The genuine algorithm eventually halts accept with a_k. Failure of original Q_k therefore entails that its eventual first-terminal elapsed **exceeds** (n_k+2)^k. Equality would be an actual success at the inclusive clock.

If t_k <=(n_k+2)^{k/(2B)}, then for sufficiently large k (n_k>k² and k>=2B),

    n_k + t_k + log(k+2)+2 <= 4 (n_k+2)^{k/(2B)},

and hence the actual native runtime is <=C 4^B (n_k+2)^{k/2} < (n_k+2)^k. The correct verified emission would then occur before the actual deadline, contradiction. This proves the claimed strict time/output-length-sensitive lower bound. In particular

    log2 t_k > [k/(2B)] log2(n_k+2) >= (k/B) log2 k.

For the stated uniform time class, log2 m=O_R(loglog(k+4)) on P_k; if the exponent g(k)=o(k log k/loglog k), then g(k)log2 m=o(k log k), contradicting this lower bound. In the unary-degree refuter-input convention one can still generate the unary argument 1^k inside the long-arm ordinary simulation with polynomial k cost, subsumed by n_k>k². In that convention m=|P|+k+2 is Theta(k) on this family, so the same proof excludes m^{o(k)}; it does not uniformly exclude m^{Ck} for arbitrary C (the constants in the real interpreter overhead matter). These are explicitly different input-encoding cost statements about the ordinary refuter, not altered source degrees.

A slightly stronger way to record the result is pointwise: for every uniformly correct pair refuter R, the fixed self-code family forces t_k >= exp(Omega_R(k log k)) and, more precisely, t_k exceeds a fixed positive power of the original tested elapsed Q_k(n_k). The argument does not prove an exponent one comparison modulo arbitrary simulation overhead. The full trace-output version of an extractor might already have such a lower bound simply from writing it; the pair-only theorem shows the obstacle even when all failure trace production is omitted.

## 4. Consequence for proof extraction and output-sensitive refutation

The pointwise bound rules out a particularly natural possible sharpening of Z815 irrespective of candidate size. Suppose one proposed a uniform witnessed positive-error selector which runs in time polynomial in its literal inputs **and its own returned pair size**, with exponent independent of k (or even o(k)). Since original dense witness length <=n on a valid positive raw, its total output size is O(n+1). On P_k, n_k>k² and m=O_R(log k loglog k)=o(n_k), so a time bound (m+n_k+2)^{o(k)} has logarithm o(k log(n_k+2)), in contradiction with §3. Thus a uniform pair-only refuter cannot be output-polynomial independent of k, even if allowed to choose arbitrarily huge genuine failure inputs. This is different from just arguing that writing a full failure chronology costs Q_k. It identifies an actual obstruction to replacing the Z815 tester by a fast search that only pays for the positive pair.

A single hypothetical conventional negative proof in the universal FP endpoint gives Z815's binary-exponent algorithm with external runtime m^{C(k+1)^q} for one fixed proof-round q (the literal degree representative of the *target* diagonal source is accounted there). On our short source P_k, its binary input base m including their additional fixed K0 remains Theta_R(log k loglog k) up to constants. If q=1 the bound is exactly forbidden by §1 even after stripping the returned actual P_k trace and keeping only its positive pair. More generally any refinement of that runtime to m^{o(k log k/loglog k)} for actual binary k is impossible, e.g. m^{O(k (log k)^a)} for fixed a<1. This closes Z815's stated caution for a linear-in-k exponent: its unrelated constant no longer obstructs this self-diagonal because the program literal length is merely logarithmic while the guaranteed small-input correctness floor is polynomial in numeric k. A one-stage witnessing sequence is already restricted by earlier direct KPT arguments; the contribution here is the actual uniform time tradeoff, applying even to arbitrary refuters not derived from KPT and to alternative extraction algorithms. We do not assert that an arbitrary proof has such an improved extraction bound. The existing q>=2 bound m^{C(k+1)^q} may have log runtime Theta(k^q loglog k), well beyond the small-arm margin k log k, and does not contradict this theorem. A length-degree extraction with base m+k and exponent Ck likewise need not be contradicted, as quantified in §3.

## 5. What does and does not follow for the size growth c_k

A fixed ordinary native exhaustive distinct-name search program E_brute (no k parameter needed) has actual time 2^{O(sqrt(n+1))} poly(n+2), by the same reasoning as §2. For every sufficiently large standard k it solves all positives through n<=k². Under P!=NP, any finite QBPoly_k exponent must therefore satisfy

    c_k > log(k²) / log(|E_brute|+2)    (up to the harmless integer rounding),

since its fixed ordinary code must have some genuine positive failure beyond k². This is a logarithmic lower bound, not Z820 Growth; more precise inverse bounds depend on actual algorithms as in P827.

The new uniform-time obstruction by itself **does not** lower-bound c_k beyond that. Even finite polynomial c_k bounds would assert only existence of positive failure pairs of lengths <=m^{poly(k)}. Finding such pairs by exhaustive deterministic enumeration of candidate raw words/assignments can cost exponential in those raw lengths and actual Q_k tests; no size premise produces a pair-only refuter with the time forbidden by §3. The opposite fallacy is to fix a pair F*,a* from R on P and hardwire a repair into a new static P'; this changes the literal code received by R, which may then return a different error. PI218's actual fixed point computes its own text and runs R **at runtime**; it does not make the output of R on that text a free literal constant and cannot guarantee convergence of repeated code patches. The q-stage bound of one KPT extraction is not a bound on the number of possible errors across a sequence of distinct repaired codes. These are exact unresolved quantifier/resource gaps, not claims about impossibility of alternative proofs.

Under ordinary P!=NP a pair refuter can indeed be computed eventually by uniform exhaustive enumeration of valid positive raws/assignments and actual bounded simulation at each input's fixed Q_k; the theorem only forbids a strong uniform speed regime. Neither an upper bound on that unrestricted search nor superpolynomial Growth follows from standard P!=NP. Accordingly no FH conclusion under P!=NP alone is established here. The new potential proof target is an actual subcritical-time normalization of a hypothetical universal-FP proof's pair-only selector (or a different lower bound excluding its full m^{poly(k)} regime), not a renaming of degree or clock. Z820's already proved direct Growth/FH route and its size-only consequence for higher theories remain intact.


Finite controls [refuter836.py](../../experiments/refuter836.py) compare exact original native dense and distinct-variable exhaustive searches on 805 raw test words, including malformed, empty, tautological and random CNFs; verify the unary-name distinct-count inequality and every actual returned V word. It also checks 75 representative small-arm logarithmic estimates and 36 large-degree runtime inequalities (using integer square roots for enormous binary k). PASS. These are ordinary arithmetic/verifier checks, not a serialized hypothetical R fixed point or evidence that a correct subcritical refuter exists. The literal self-code and actual fixed-overhead simulation proof is the paper argument above.
