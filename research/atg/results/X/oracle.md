# X-O · One shared test per length

Revision 1, X, review requested from coordinator and L. Proposed proof for the p. 13 stress test in a **changed model**. It supplies an explicit failure of extending the ordinary argument to arbitrary tuple tests. It deliberately violates the proposed large-menu hypothesis.

## Quantifiers and model

There is a single oracle A such that P^A differs from NP^A and a single deterministic polynomial-time oracle refuter supplies a common witnessed failure for **every** valid program at each admissible code length m≥506. The common formula has Θ(m²) bits. The negation says that every oracle separating the classes defeats every candidate common-formula polynomial refuter on some length or program. For the claimed construction, one inconsistent commitment, a successful native answer, or one correctly deciding member of the enumeration suffices to break the proof.

Keep the ordinary clauses and add one special formula F_m consisting of a positive oracle gate on 4m consecutive variables. Use open token 110, 4m positive unary indices in order, close token 111. No other gate form is needed. Its only accepted answers are 4m-bit words w with 00w in A. Thus

    n_m = 6 + 6m(4m+1) + 24m,   T_m = (n_m+2)^2.

For the challenged machines allow an extra append-only query buffer, initially empty. Each transition can append at most one bit, request membership and clear the buffer, or leave it alone. A membership response can determine the next state. For specificity use unary state count, v1 rows with an extra two-bit action none/append0/append1/query and a second destination for a positive reply. The original destination handles other cases. Invalid field and length checks extend literally. There are at most 2^m valid descriptions, all of length ≥506. In T steps a program makes at most T queries of length ≤T. This proof works for any code satisfying those bounds. The pair verifier is external. Reserve separate lookup addresses

    01 1^m 0 bin_j 0…0

of total length L_m=3(m+1)^6, with fixed width ceil(log₂(4m)) for the zero-based index j. These are unique. Use 10x as a third namespace for separating the oracle classes. All unused addresses have value zero.

## Construction with a common table of answers

Enumerate deterministic clocked oracle deciders with clocks n^k+k for positive integer k, allowing repeated machines with larger clocks. This covers every polynomial-time decider on sufficiently large inputs. The diagonal language on 1^N asks whether some N-bit x has 10x in A. This is in NP^A by guessing x. Process m consecutively starting at 506, including lengths with no programs. Stages cover finite intervals with increasing endpoints M.

At each stage choose N so large that 10x for |x|=N is untouched by every earlier simulation, and 2^(N−1)>N^k+k+1. Set M=N^k+k larger than the previous endpoint. Consider a zero world with no positive sparse address this stage, and 2^N candidate worlds, each setting exactly one fresh 10x to one. Prior committed data are identical, and all other undecided answers default to zero. For each successive m through M, do the following.

1. In each remaining world, including the zero world, simulate every m-bit program on F_m through the deadline. The assigned tuples for shorter lengths and their lookup records are already common. For each world exclude every w for which 00w was probed **in any program simulation so far in that world**, including earlier stages. Also exclude each 4m-bit candidate just output, even if unqueried. Earlier completed-stage deciders cannot have probed these addresses since 4m exceeds their clocks.
2. The excluded set size per world is at most B_m = 2^(m+1)(T_m+1), by summing over code lengths through m. A fresh witness is available even after excluding all zero-world bad words. Averaging uniformly over the remaining words, the mean fraction of candidate worlds they spoil is at most B_m/(2^(4m)−B_m) ≤ 2^(−m). For m≥506 use T_m+1 ≤ 2^m, which follows at 506 and persists since the polynomial increases by a ratio less than two. Choose one such word w_m and discard the spoiled worlds.
3. In every surviving world set 00w_m to one and encode its bits at the lookup addresses. The new tuple was never probed there. The lookup addresses cannot have been probed because T_j ≤ T_m < L_m for j≤m, and earlier stages' decider clocks were below m. No prior transcript changes. Every current m-bit program fails on the now satisfiable F_m. All other 4m-bit labels stay false.

The sum of discarded fractions over m≥506 is less than 1/2. More than half the candidate worlds therefore survive this stage. Simulate the stage decider on 1^N in the zero world. The candidate worlds agree on **all** tuple and lookup addresses and differ only on their unique 10x. If the decider accepts, commit the zero world. If it rejects, commit a surviving world whose special address it never queried, possible by the bound on N. The transcript is preserved in that world. In either case the decider is wrong.

Future stages choose fresh sparse lengths beyond every previous query length, including the native deadlines, and later tuples and lookup records have lengths exceeding this stage's decider clock. Prior program probes of larger tuples remain excluded at their eventual processing. This induction preserves all committed computations. Thus the language defeats every clocked decider. The averaging argument only requires finite choices and has no efficient-construction premise.

## Costs, scope and falsifiers

The refuter reads m, generates F_m and reads 4m bits at the specified addresses in O(m^7) time with direct serial construction. The answer length is 4m. Pair serialization and ordinary validity checks are polynomial. For invalid programs the empty formula and assignment still work. Native clocks are separate, no advice or free scheduler is needed. The oracle construction enumerates exponentially many worlds and programs and need not itself run in polynomial time. Verification uses the change of language above.

The common formula gives τ^A(m,m³)=1 on every admissible m. Thus this argument fails the project G₁^A requirement outright. A stronger simultaneous barrier stays open here. A falsifiable next test is to replace the single F_m by a menu and prove that every subfamily of size ≤m² misses a program, while jointly preserving the committed decider and program transcripts.

For a finite trace, run `python3 -B audit.py` from this folder. The fresh-tuple row uses m=506 for arithmetic, independent of admissibility. Probes 0,0,2 and the unqueried output 1 receive zero, and 3 receives one. A positive gate with only the joint pattern 11 satisfies no single-bit change from 00. A false ordinary clause exposes a literal that can be made true directly. An oracle gate has no such guarantee, and disclosing the correct pattern can cost many bits. This trace verifies no infinite-stage assertion.

The standard diagonal language and no-query argument can be compared with [MIT 18.405J, Lecture 2, Theorem 3.7(ii), pp. 3–4](https://ocw.mit.edu/courses/18-405j-advanced-complexity-theory-spring-2016/MIT18_405JS16_Relativ.pdf#page=3) on [Baker, Gill and Solovay](https://doi.org/10.1137/0204037). The common records, candidate-world averaging and menu conclusion above require their own proof. No novelty or v1 transfer is asserted.
