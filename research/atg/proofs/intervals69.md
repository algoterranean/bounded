# PI-90 · Uniform computation on two kinds of intervals

Cycles 67–70. PI, D and A with independent review in [X70](../results/X/cycle70.md). See [D69](../results/D/cycle69.md) and [A69](../results/A/cycle69.md). All tables and formulas are ordinary v1. Use verified inclusive success, allowing any legal answer. External procedures read the full description.

Let PB mean that some one polynomial bounds the shortest witnessed failure for every valid table. Call a set robust here if for every integer i it contains intervals [b,b^i] with arbitrarily large b. For a fixed sparse syntax, take admissible lengths in each interval.

## One pair of contestants for all inputs of a length

Suppose PB fails. On one common robust set S, eventually for each fixed integer C≥1 and rational 0<δ<1, a single program of at most h=floor(n^δ) bits solves all positive words through n^C. For each i choose arbitrarily large m with a program having no failure through pair length (m+2)^(4i³+3). Bounded exceptions could be absorbed into a larger power unless there is a perfect program, which can be padded and its halting destinations remapped. Take disjoint intervals [m^(2i),m^(2i²)] with i growing. The same program works throughout such an interval eventually for each fixed choice, since 3n^C+1≤3m^(2Ci²)+1. The draft exponent 4i²+3 failed for C>2 at the far endpoint. The cubic choice is essential to this version.

Every fixed predicate of the polynomial hierarchy admits a uniform polynomial-time referee with two h+1 bit hints. On S eventually **one hint wins on either side against every opponent and on every input of length n**. Pad hints with a delimiter and give malformed codes the invalid default.

Eliminate quantifiers on ordinary finite inputs as in [PI-89](induction65.md), retaining the proposed solver as an argument. Choose p to cover all simulated words on all valuations. For hint u compile a word asking for a verified miss of u through word length n^p. Include the word guard and a pair bound 3n^p+1. Choose r>p to cover the resulting formula lengths. Run the second hint v on this word. If v supplies a verified answer use v to evaluate the original predicate. Otherwise use u. A solver through n^r placed first can never be replaced. Placed second it exposes every inadequate first program or leaves an adequate one. Multiple output bits and adaptive calls to fixed PH predicates use the same argument with p chosen last. Enumerating the game gives deterministic time 2^O(h) times a polynomial on S.

## Construct a canonical hint from unary n

Choose three increasing fixed powers B,H,H′. B suffices for prefix-extension tests asking whether there exists a valid short code with the prefix and no fault through n^C. These tests have fixed bounded alternation. H covers all compiled questions about misses through B. H′ covers all compiled questions about misses through H. On large lengths of S there exists e of length ≤h good through H′.

Run a single [A64b](../results/A/cycle64.md) competition on short valid programs. Row u wins column v when v fails to show a miss of u through H by the compiled query. Row e always wins. A certified cover contains a row u* that beats column e, so u* is correct through H. Have the returned rows test one another for failures through B. A good row survives and u* eliminates every B-bad row. Use any survivor to answer the prefix-extension tests, first minimizing length and then bits. This returns the same first correct program on every successful run. The list itself need not be canonical. This removes the second competition in D69a.

The smaller-query sampler of A69 gives O(1+h/log(h+2)) expected batches, O(h+1) nondeterministic bits per query and O((h+1)²/log(h+2)) expected coins. The explicit question lengths and deterministic verification times remain polynomial in n. The expected number of queries is polynomial in h. Thus for each fixed ε>0 a sufficiently small δ gives ≤n^ε expected total witness and random bits. The preparation runs in expected polynomial time everywhere. Outside S it may give a default or incorrect program. No test recognizing S is assumed.

## Consequence of P ≠ NP alone

On a possibly different robust set, every fixed polynomial-time decoder with logarithmically many additional bits eventually fails even with input-dependent bits, on one common positive per eligible length. For the first i clocked decoders enumerate all advice strings through i floor(log n) bits at each length in a polynomial interval of admissible paddings of one SAT seed. If every sufficiently large yes seed gave a verified answer anywhere in this experiment, the exhaustive trials and verification would decide SAT in polynomial time at fixed i. Choose unbounded hard seeds successively. [D69b](../results/D/cycle69.md) supplies the exact padding and machine bounds.

When both premises hold the easy and hard intervals may be chosen alternately. Subpower advice and logarithmic advice are different resources. Neither simulation supplies a failure on a refuter's selected challenge. Compare [Fortnow and Santhanam, robust simulations](https://www.research.ed.ac.uk/files/17928480/Fortnow_Santhanam_2011_Robust_Simulations_and_Significant_Separations.pdf#page=9).
