# ROOT2399 — Single shallow universal generator already captures global PCM

## Motivation

A tempting way to weaken Paper II PCM for the V⁰ weak case is to quantify only over shallow (bounded-comprehension, uniform AC⁰) unary formula generators while still allowing arbitrary polynomial-time witness routines and all infinite P-decidable unary neighborhoods. This restriction does **not** weaken PCM. In fact a single fixed shallow universal CNF generator, tested on arbitrary P-neighborhoods, is already sufficient. This is a negative reduction theorem about the premise itself, not a lower bound or a new independence result. It clarifies what a genuinely weaker premise must restrict.

## Original PCM and precise single-generator version

Use the exact Paper II definition. Fix an effective list of actual polynomial-clocked ordinary unary search routines h_j; using literal native machines instead is equivalent by ordinary polynomial-time compilation. For each fixed polynomial-time CNF generator g(1^n) (allow malformed output, which has no accepted witness), and each infinite P-decidable unary neighborhood S, PCM asserts:

* some fixed h_j gives genuine Val(g(1^n),h_j(1^n)) at infinitely many n in S; or
* there is an infinite P-decidable S' ⊆ S and a partial computable b(j) that, whenever the row A_j = {n in S': Val(g(1^n),h_j(1^n))} is nonempty, halts with a bound on its cardinality. Empty rows need no convergence.

The effective listing must allow a computable translation from the code of a fixed polynomial-time routine with explicit bound to an index in the listing (the original actual clocked-machine enumeration has this property). No effective choice of S' or b is required.

**Single-H-PCM:** same assertion, same witnesses and all neighborhoods, but g is one FIXED explicitly defined bounded-comprehension unary generator H. Then

> PCM ⇔ Single-H-PCM ⇔ PCM restricted to all ordinary bounded-comprehension unary CNF generators (with witnesses and neighborhoods unchanged).

The precise uniformity is FO/bounded-number-definable polynomial-output functions on the explicit unary input, i.e. the ordinary two-sorted V⁰ shallow functions. No claim about the case where the class of allowed neighborhoods or finders is itself restricted, or the hull lacks the universal generator's actual unary parameter.

## Construction of H

Index polynomial-clocked generator descriptions by i≥0 using an ordinary finite binary machine-table/clock description encoded as a natural number, with attached integer k_i≥1 such that the literal accepted computation of g_i(1^n) takes at most (n+2)^k_i steps. Enlarge the exponent as needed for a fixed algorithm, including compile overhead; invalid codes are rejected. The code can be parsed uniformly in polynomial time in its bit length, without testing semantic totality, by running it for the declared clock and using a malformed default on failure.

For fixed i put
    f_i(n)=2^i (2n+1)^(k_i), n≥1.
This is injective, strictly increasing, polynomial in n with fixed i,k_i, and pays the original clock since (n+2)^k_i≤(2n+1)^k_i for n≥1. The sets of images for distinct i are disjoint (2-adic valuation of f_i(n)=i). Given unary m, a fixed polynomial-time machine computes m's valuation i, parses the generator/clock code i, checks whether the odd part is an exact odd k_i-th power, and recovers n≥1 if so. It can perform capped integer arithmetic in polynomial time in m, reject if no exact root or invalid code, and refuse simulation beyond m paid steps. The explicit code i is at most log₂m and k_i encoded in it is bounded in magnitude by a polynomial in m; root testing is capped at m. A standard universal deterministic interpreter's overhead is polynomial in m and actual description length, independent of i. This uses no uniform evaluation of arbitrarily high polynomial degrees at the original n without padding.

Define one fixed NP verification machine M on unary 1^m: decode (i,n), run the clocked g_i on 1^n, interpret actual returned raw historical CNF, then verify a proposed appropriately framed assignment. Enforce the historical legal/malformed guards and exact witness width; reject invalid decoding. The whole fixed verifier has a uniform standard polynomial-time bound in m and polynomially bounded witness length. For input m=f_i(n), a genuine accepted computation with its auxiliary witness projects to a satisfying assignment of g_i(1^n). Conversely given an actual satisfying assignment, simulate the deterministic verifier (including the actual g_i computation) to get its complete accepting tableau.

Let H(1^m) be the ordinary fixed-machine Cook–Levin CNF for this verifier, with actual fixed-polynomial rectangular computation budget and paid witness fields. This can be emitted by fixed bounded-number comprehension on the unary input length: local tape/state alphabet and transition constraints have fixed arity, row/block addresses are bounded polynomial coordinates, and each unknown bit/gate gets a fixed positional variable index. Use the positional fixed-block historical unary-name serialization from R2385/D2378, padding blocks with tautologies and final width anchor. Thus H is one V⁰-definable shallow formula constructor; generating H does not execute the universal machine or compute g_i outputs. This is an external ordinary Cook–Levin construction with the stated fixed rectangular serialization, not a claim of a newly materialized universal native interpreter or a full kernel derivation. The historical witness encoding is the exact marked raw Val, and its witness tuple is explicit. All accepted H witnesses project in ordinary FP to the corresponding g_i assignment; any FP h_j called on n produces a witness for H at m by full actual verifier replay and tableau filling if valid, and a known invalid unmarked dummy otherwise.

## Pull back the two PCM branches

Given g_i and an arbitrary infinite P unary neighborhood S, define S*= {f_i(n): n in S}. S* is an infinite P unary neighborhood by exact inverse decoding, and membership in S can be tested after recovering n≤m. Apply Single-H-PCM to H,S*.

If there is a fixed H finder h_l succeeding infinitely often on S*, define g_i finder k(1^n) by evaluating h_l(1^{f_i(n)}) and projecting its actual H witness to the historical raw assignment. That is an ordinary polynomial-time unary routine for fixed i,l, and succeeds infinitely often on S. No density condition is used.

Otherwise obtain S*'⊆S* infinite P and the partial computable count b_H. Set S'={n:f_i(n)∈S*'}, infinite and P because f_i is polynomial for fixed i and is a bijection of S to S*. For each index j of a source finder, effectively compile a clocked FP finder τ_i(j) on m: decode the image n, run h_j on n and actual g_i on n, test Val, produce the actual accepted fixed-verifier tableau assignment if valid and the invalid dummy otherwise. Its declared clock is a computable polynomial bound depending on i,j, not a uniform degree bound across all j. On every m=f_i(n),
    Val(g_i(1^n),h_j(1^n))
      ⇔ Val(H(1^{f_i(n)}), h_{τ_i(j)}(1^{f_i(n)})).
Injectivity gives equality of the cardinalities of the two corresponding rows on S' and S*'. In particular the H row is nonempty exactly when the source row is. Define b_i(j)=b_H(τ_i(j)), an ordinary partial computable map. It converges when the source row is nonempty and bounds its cardinality. This is the second original PCM branch. Even a one-way success-preserving lift is sufficient to give the upper bound; the chosen dummy makes it exact.

This proves Single-H-PCM⇒PCM for every g_i,S; converse immediate. No complexity assumption is used. Since H itself is shallow, even restricting to *all* shallow unary generators cannot weaken PCM. Likewise the neighborhood-wise positive-only IO-US variant restricted to H is equivalent to ordinary IO-US (use neighborhoods, or mask off the neighborhood by a contradictory formula). Ordinary IO-US on the single H with **no neighborhood quantification** is not claimed to imply IO-US globally: its infinite successes may concern different encoded programs.

## What to weaken instead

This is a real barrier to a natural proposal, not a proof that PCM cannot be weakened. The one fixed H is universal only because arbitrary P neighborhoods can isolate each padded computation, and FP witness routines can fill the entire tableau and project. A genuinely weaker premise needs to restrict the allowed neighborhood family, witness finders, or actual selected source keys not containing H's padded case families, or bypass PCM by another model argument. Any narrower assumption must still be sufficient for one literal complete SAT candidate and its new-key/record closure. Merely changing the generator's circuit complexity from P to AC⁰ while keeping everything else does not do it. A similar theorem applies to any source-generator class admitting uniform fixed-verifier Cook constructions.

## Verification scope

Local Lean checks establish row-count pullback along injective parameter maps, partial count composition, infinitude correspondence for strictly increasing maps, and the finite witness projection interface. Python checks use an explicit small toy finite generator family, padded unary lengths, actual marked historical CNF Val and safe dummy/lift/project, and finite conflict row cardinality. These validate the reduction's arithmetic and record transport pattern; toy H is not the newly materialized full universal Cook–Levin machine. The main proof uses standard uniform fixed-machine Cook–Levin and the existing bounded fixed-block serialization results, not a new kernel formalization of their semantic interface. No GitHub push.
