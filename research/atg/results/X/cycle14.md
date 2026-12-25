# X14 · AC⁰ selectors, short outputs and the hidden permutation endpoint

**Delta.** The proposed PI-16 long-output exclusion passes. A separate short routine removes its alternative. The only external inputs here are criticality of AC⁰ and a lower bound for iterated permutation matrix multiplication. The hidden bits are independent uniform bits supplied in the machine table. The argument does not search for a satisfying assignment.

## Claim and quantifiers

Fix a constant depth and polynomial size bound for a nonuniform AC⁰ selector with the zero-padded convention of [PI-14](../../proofs/locality.md). Assume its response is a valid witnessed failure on **every** legal table. In particular it must be valid after the edits below. Put w = ⌈log₂ m⌉. There are constants C,J′ and a distribution of valid q-state tables such that, for every sufficiently large q and every such selector,

    Pr[returned formula length n ≤ m²/w^C] ≤ w^J′ / m.

The distribution may depend on the circuit bounds and q. Only the padded bits through the displayed horizon times three plus one need AC⁰ circuits. In particular no such selector whose formula lengths are all below that horizon exists, even for isolated sufficiently large q. Full validity on all inputs is essential for the short argument. This is a statement about a selector class and an explicit input model.

## 1. External facts and a sensitivity consequence

For a constant-depth polynomial-size circuit bit there is a fixed A such that an independent random restriction leaving probability p = w^−A free and otherwise setting unbiased bits satisfies

    Pr[DT depth ≥ D] ≤ exp(−D).

Take A large enough relative to the depth. Smaller p only further restricts the function. See Rossman, [Criticality and Decision Tree Size of AC⁰, Theorem 6.1](https://www.math.toronto.edu/rossman/criticality-circuits.pdf). In particular, on a uniform input X a bit computed by any fixed polynomial size and constant depth has expected sensitivity poly(w). Indeed generate the restriction from X by independently retaining each coordinate with probability p. At the surviving point each retained sensitive coordinate must be queried on its decision path, since the neighbor also survives. Thus p times the expected sensitivity is at most the expected restricted decision depth, bounded by the geometric sum. For compositions of a constant number of circuits we may increase A. A vector of r bits has expected number of coordinates changing at least one bit at most r times the per-bit bound.

Use W × W permutation matrices, each with one 1 per row and column. Write π₁,…,πₖ for the corresponding maps from row to column and a = πₖ⋯π₁(1). For k = ⌊log* W⌋ tending to infinity, no polynomial-size constant-depth unbounded-fan-in AC⁰ circuit decides a = 1 on all such inputs. The promise and the (1,1) entry are in §1.1 of Rossman, [Formula Size-Depth Tradeoffs for Iterated Sub-Permutation Matrix Multiplication](https://eccc.weizmann.ac.il/report/2024/107/download/). Use the **PMM tradeoff in §1.4 after Theorem 1.6**, which gives formula size W^Ω(d k^(1/(2d+O(1)))) for fixed depth parameter d. Unfolding a polynomial-size circuit of constant depth gives a polynomial-size formula. Taking k this small avoids any larger-range or bounded-fan-in issue.

## 2. Native short routine

Choose the large fixed B of §5 and put H = w^B. Let W be the largest power of two at most q/(log₂ q)^(2B+4). Thus W = m/polylog(m). Use the PI-14 trie through h = ⌊(log₂ q)/4⌋. After reading bit h+1 rewind and scan through H+1. Up to H, finite control records length, partial token, current unary run and maximum M, taking O(H³) states. On a valid input this computes the exact number M of required assignment bits. For n > H dispatch to the long routine, rewinding as needed. For h < n ≤ H and M = 0 accept with empty output.

For each i from 1 through H take an independent uniform chain of k permutations of [W] and an independent uniform bit vector Pᵢ in {0,1}^W. Let aᵢ be its chain endpoint starting at 1. On a short input of positive M, emit

    P₁[a₁], P₂[a₂], …, P_M[a_M]

and accept. For each M use a copy of the first M chains. Each layer has W states and jumps by one transition to the next layer at its specified image. The terminal layer emits the payload bit and starts the next chain at 1 or accepts. The copies use the **same** parameters for each i. All remaining rows can be fixed legally. Inputs and work heads can stay still during these jumps. This costs O(H²(k+1)W) = o(q) states. It takes O(n + M(k+1)) = o(n²) steps uniformly for n > h. At n ≤ h the trie already returns a satisfying answer when one exists in at most 2n+3 steps. Remaining space suffices for a disjoint Θ(m)-bit long bank as in PI-14.

With one-hot matrix inputs, every bit of a jump destination is the OR of an appropriate fixed subset of one row of the permutation matrix. The terminal emission bits are constants, payload literals or their complements. Copying logical variables over several legal transitions or several M values merely wires the same input bit to many places. The map from the permutation promises and independent payloads to the native code is AC⁰.

## 3. A detectable edit gives an endpoint list

Fix the long bank arbitrarily or sample it independently. Let f be the first 3H+1 padded response bits of the original table. From f define bᵢ for 1 ≤ i ≤ H by taking the OR over j = 0,…,H of

    [prefix 1ʲ0] AND f[2j+1+i],

with one-based positions. This is AC⁰. On n ≤ H these are the assignment bits with zero padding. Use the ORIGINAL bᵢ throughout. Let Eⱼ overwrite Pᵢ[aᵢ] with bᵢ for i ≤ j and leave everything else as in the original table E₀. All copies of the logical bit are changed together.

If n ≤ H, some consecutive edit must change the first 3H+1 response bits. Otherwise E_H still receives exactly the same witnessed pair, since the unary delimiter, F and the determined assignment length fit inside the prefix. The short routine would accept that assignment by the deadline. No unchanged short failure is possible.

For each i consider as variables its own permutation matrices and Pᵢ. Treat every other chain, its endpoint, all other data and the long bank as fixed advice independent of these variables. In addition to f, define g to be the first 3H+1 response bits evaluated at E_{i−1}. This is also AC⁰ because only the earlier, advised addresses are used, their new values being determined in parallel by f. The circuit never computes aᵢ. Define the list

    Lᵢ = {u in [W] such that flipping Pᵢ[u] changes f or changes g}.

All W membership tests are AC⁰ by evaluating the original and flipped circuits in parallel. Conditional on all permutations and other data, Pᵢ is uniform, so §1 gives E|Lᵢ| ≤ w^J for some fixed J, uniformly in i and all the advice.

If the ith edit changes the response prefix then aᵢ belongs to Lᵢ. Indeed the edit flips that bit. If flipping it in the original table already changes f we are done. Otherwise every earlier replacement value is unchanged, so g on the flipped original input is precisely the response prefix after the ith edit. This proves the claim even though earlier replacement values depend on Pᵢ. It follows that

    Pr[n ≤ H] ≤ ∑ᵢ Pr[aᵢ ∈ Lᵢ].

## 4. Why the endpoint list is impossible

Suppose the left-hand side exceeds H w^(J+5)/W. Some fixed i has hit probability greater than w^(J+5)/W. Keep averaging over the advice and Pᵢ. We turn this list into a randomized test for the (1,1) entry on **every** promised input chain π₁,…,πₖ.

Choose σ₀ uniformly among permutations fixing 1 and σ₁,…,σₖ independently uniformly among all permutations. Replace the input by

    π′ⱼ = σⱼ πⱼ σ_{j−1}⁻¹.

Apply the list circuit to this chain with independent fresh payload and other advice drawn as above. Test whether σₖ(1) belongs to the list. For fixed coins the relabeling is just a rewiring. There is no need for a circuit generating random permutations.

For any fixed input chain, the transformed chain is uniform and independent of σ₀ by the bijection obtained by solving for successive σⱼ. Write Π and Π′ for the full products. If Π(1) = 1, the candidate σₖ(1) is the true endpoint Π′(1), so the test accepts with probability greater than w^(J+5)/W. Otherwise

    σₖ(1) = Π′ σ₀ Π⁻¹(1)

is conditionally uniform among all W−1 wrong endpoints, even given the transformed chain and all list advice. This uses randomness of σ₀ fixing 1. Thus the false acceptance probability is at most w^J/(W−1). The list circuit is given only the transformed matrices and independent data, never the relabeling coins.

Take an OR of ⌈W/w^(J+2)⌉ independent tests, then an AND of W² independent such ORs, then an OR of W² independent such ANDs. In the true case the innermost miss probability is at most exp(−w³). One AND misses with probability at most W² exp(−w³) < 1/2. The final miss is at most 2^(−W²). In the false case the inner OR accepts with probability O(w^−2), so the final error is at most W² 2^(−W²) eventually. Both errors beat a union bound over (W!)^k promised inputs. Fixing all coins gives an exact AC⁰ circuit of polynomial size in W, contradicting §1. Consequently

    Pr[n ≤ H] ≤ H w^(J+5)/W = polylog(m)/m.

No success condition on a random restriction of the permutation matrices was used.

## 5. Independent long-bank audit

Fix any short parameters. Sample the long bank uniformly, equivalently sample an independent p-restriction and complete its free coordinates uniformly. Use D = ⌈w²⌉. By §1 and a union bound, except with probability exp(−Ω(w²)) all relevant output bits and the flag that the first H+1 bits are all ones have decision trees of depth ≤ D. This flag says n > H. Include its extra depth in the choice of A.

Use the PI-14 binary concatenated generator G with multiplier ⌈D/p⌉, field width ℓ = Θ(w), dimension K = ⌈C₀t/ℓ⌉ field symbols and S = 64ℓ C₂⌈D/p⌉K raw bits for t = ⌈√n⌉. For n > H choose B > 2 so t ≫ ℓ. Then S = Θ(tD/p). For all n through m²/w^C this fits the long area by taking C > 2(A+2) sufficiently large. The case t within one rounding unit of the upper endpoint is included. Every nonzero binary Gv has weight at least S/8. The probability that fewer than pS/16 of its positions survive is at most exp(−pS/64) by the binomial lower tail. Since there are 2^(Kℓ) = exp(O(t)) vectors at a given t, summing over them and over all t costs at most exp(−Ω(w²)) for large m. This event and the decision-tree event use the same restriction. Independence between them is unnecessary.

If any completion of such a good restriction has H < n ≤ m²/w^C, minimize n over the completions with n > H and then minimize the PI-14 descending list of long unary runs. Freeze the flag path, delimiter path and the PI-14 token and assignment paths on this baseline. Only O(Dt) free bits are fixed. Choose C₂ large enough before C so that fewer than pS/16 bits are fixed by these paths. At least one free coordinate remains in every nonzero Gv, hence the surviving transpose has full row rank. Fixed values translate the image. Install the PI-14 compressed gap stream and truncate at the actual maximum index. This contradicts validity of the new selected failure. The native time is O(n log(n+2) + n⌈D/p⌉ poly(w)); choose B larger than A+2 plus that fixed polynomial degree, with slack. The short dispatcher costs O(n) on this path.

Thus the probability of an intermediate length is at most exp(−Ω(w²)), conditional on every fixed short bank. Combining with §4 proves the claim. The proof concerns nonuniform bounded-depth selectors and gives no general polynomial-time separation.
