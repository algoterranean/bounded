# PI-91 · Local bounded comprehension without a larger SAT list

Cycles 67–71. PI, G and Z with [X70](../results/X/cycle70.md) and [L71](../results/L/cycle71.md). Use [G67](../results/G/cycle67.md) and [Z69](../results/Z/cycle69.md) for the full finite estimates. This is a parity arithmetic result for ordinary v1. It requires no separation premise.

## Exact scope

Fix an unbounded sequence of admissible lengths n with dimensions given by shallow guards or certificates. Write A≪B when A log^c(n+2)=o(B) for every standard c. For 1≤u≤n choose S,J≥1 satisfying

    S ≪ u n^(1/4),             J ≪ u/n^(1/4).

At one n above every standard numeral there is a model of the true universal nonuniform AC⁰[2] expansion, hence also a V⁰(2) reduct, with all the following.

1. Every represented ordered circuit of at most S gates on at most S inputs has a full evaluation.
2. Every list of at most J ordinary words of length at most n admits simultaneous decisions and a verifying assignment for each positive word.
3. For each fixed old shallow matrix on arbitrary represented parameters, each fixed quantifier pattern of k bounded string blocks of total individual block widths wᵢ, and t rows with t∏(1+wᵢ)≤S, the truth bitmap exists. The leading existential can have a witness rectangle on positives. A leading universal can have a counterexample rectangle on negatives. String lengths and guards are charged inside the rectangular widths. Numerical bounded quantifiers are allowed in the old matrix. No new oracle occurs in it.
4. One list of n words of length n admits no represented submission of u distinct addresses and their correct decision bits. The increasing r=o(u) unmarked error version of PI-77 also holds.

For example u=ceil(√n), S=floor(n^(3/4−ε)), J=floor(n^(1/4−ε)), 0<ε<1/4. For fixed dimensions the collection implication under the first two grants is true by finite concatenation and unprovable above every fixed standard floor. Standard truth excludes a proof of the opposite. Including all local instances at a designated scale is also consistent with the negative model. An axiom requiring an internally correct SAT circuit with its entire gate vector is absent. Thus this does not prove the square-root endpoint of PI-83.

## Why returning witnesses costs less than guessing them

Use n independent labels. Each XORs log n majorities of odd blocks of length ℓ of order √n/log^c n, with c sufficiently large for the v1 wire construction of G67b. One-hot signs set input bits. OR, AND and parity on raw bits and guessed replies have pointwise probabilistic polynomials over the binary field of degree polylog n.

For a fresh existential batch guess just the **number** of true rows. A candidate certificate specifies the decisions and actual positive witnesses with fixed rejection defaults. Test that the correct number of positions is marked, and enforce every positive verification. At the true count this forces the right decisions. Counting on a fixed guessed vector is external to the shallow circuit. Isolate the whole certificate by one affine bucket as in G67a. Reuse choices for repeated entire requests. For each fixed number of batches the count and dimension guesses cost only polynomially many possibilities. A full gate vector is unique given its circuit. For ordinary SAT, the canonical certificate costs O(√n log n) bits on each row. It stores small names and the names and values at a fixed grid through long unary runs.

For unambiguous transcripts of total width C, approximate validity for each fixed guess with error below 2^(−C−4) by exact majority of O(C+1) copies of a shallow approximant. Union over all guessed transcripts at each point. On at least half the successful points, all guesses are correctly tested and every genuine prediction bit is correct. To represent a product of b predictions sum over all guesses the product of one validity polynomial and b prediction polynomials. The degree is O((C+1+b)polylog n). The verification cost occurs only once. The sum measures dimension and is never executed by the caller.

## Extra quantifier blocks

Use Z69b,c instead for arbitrary fixed k. Correct selection now uses a fixed polynomial-size list of affine buckets hitting a singleton in every nonempty candidate set. For any one finite fragment the number of possible encoded requests is at most exponential in a polynomial. Independent repetitions and a union bound supply the list. Use the first singleton and its witness, or a fixed negative default. These choices precede the approximation coins.

A truth test over v more bits multiplies the degree by O(1+v). Amplify each child to error below 2^(−v−4) by exact majority and combine the 2^v answers with a constant number of random linear tests for OR. Complement handles AND. At the outer block, compute the entire candidate truth vector accurately at each actual prefix, using an extra logarithmic margin. Detect nonempty and nonsingleton buckets by testing candidate bits and pairs. Use a short guessed bucket index and one candidate membership test. The vector and index polynomials are shared across every proposed next response. Thus the first false reply is killed at a true prefix. Only true prefixes need simultaneous accuracy. The product of transcript tests has degree bounded by the sum of the row budgets times a polylogarithm.

For variable shapes recheck the shape including the guards before every reply, defaulting immediately on zero rows or invalid shape. For fixed arity and polynomial ranges the shape cost is polylogarithmic. Use all suffix operations and their duals with earlier witnesses as parameters. On passage to the hull, induction on syntax gives agreement for the indicated boxes. No bound is assumed on the degree of terms outside the fixed fragment.

## Rank and omission

[The grouped pivot proof](../results/G/cycle67.md) uses the majority basis of X57b. In each label bank mark the first block whose monomial degree is below the top B degrees, B of order √ℓ/log n. An occurring majority at this pivot pays B/2 in score. A raw variable increases score by at most two, including overflow. The discount on high degrees pays for pivot changes. Remove g=ceil(8(D+1)/B) pivot factors at once, with D the degree overhead of checking all replies. A removed majority equals its label plus nonpivot majorities on the successful set. Multiply nonpivot factors first. Use the product representation for labels with extra degree at most gd for d=polylog n. The possible gain 2(D+gd) is strictly below gB/2. Induction bounds rank by the number of terms with fewer than g pivots. The no-pivot fraction per bank is superpolynomially small. Allowing g exceptional banks costs O(g log n) bits.

The full label count on a fixed patch is thus ≤2^(−n+o(u)) as a fraction of all inputs since D=O((S+J√n log n+1)polylog n). Use the covering patches of PI-76 for unsubmitted addresses. Success has probability ≤2^(−u+o(u)). For the increasing error version use the PI-77 Hamming margin as well. All fixed finite sets of candidate terms can be avoided jointly. Ground instances include the local operations, old-language checks and a discrepancy index for each failed submission. Polynomially many index guesses at fixed fragment size fit the margin. Standard finite realizations, compactness and ground closure as in Z69 give the stated model.

## The counting axiom

Separately take n rows of odd width n or n−1. Ask for all n ordinary majority bits. One block per row suffices since the no-pivot logarithmic loss O(n/log n) is now o(n). With S=floor(n^(3/2−ε)) and J=floor(n^(1−ε)), 0<ε<1/2, the degree loss is o(n) too. All three grants coexist with a missing majority bitmap. Individual majorities are available through evaluation. The cumulative count vector for the concatenated rows of length at most n² would give that bitmap by differences at endpoints. Hence one such vector is absent. This separates a particular local grant from the counting principle of VTC⁰. It is a model of the weaker base, with no claim of independence over VTC⁰.
