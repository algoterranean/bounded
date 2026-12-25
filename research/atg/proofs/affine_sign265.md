# PI-173 · Affine-rank conditional expectations on actual trace-preserving sign boxes

Cycle 265, proposed paper theorem for independent review. Dependencies [D260](../results/D/cycle260.md), [PI-170](activity224.md), exact native v1. This is an actual restricted original-error extractor, not just a conditional competitor exclusion. No independence claim.

## PI-173a · A charged affine probability condition yields a genuine error

Use D260's actual retained incumbent v and a covered positive word F with successful emitted assignment a. Compute the free-sign occurrences (all actual visits, including halt) whose simultaneous toggles preserve the complete native trace and its clock. Let H contain the fixed-only clauses and let T be the union of names of exposed mutable clauses, as in D260. D260 proves: if any verifying assignment b of H differs from a on a name in T, construct a positive same-length word G inside the sign box with a supplied verifying b, for which v reproduces its actual emitted a and a fails. Through the same horizon this is a v miss, giving an original e miss by the PI-170 pullback.

Supply an explicit affine family b(z)=a+Mz over F₂, where M is an n_variables×p binary matrix (p polynomially charged; no rank independence needed). Let E_0 be the event b(z)|_T=a|_T. Its probability on uniform z is 2^{-rank(M_T)}. For each clause C of H, E_C is the event C is false on b(z). It is an explicit affine system in z: each literal must be false after substitution; write the required value of its named variable as one linear equation. Repeated literals are harmless, contradictory signs give inconsistent system. For any subcollection I of these events (including E_0), their simultaneous event is a single explicit affine system. Its exact probability is 0 if inconsistent, otherwise 2^{-rank}, computed by Gaussian elimination. All computations have polynomial cost, including exact rational bit lengths.

Fix an odd positive standard integer d. Form the odd Bonferroni sum

    B_d = Σ_{j=1}^d (-1)^{j+1} Σ_{I:|I|=j} Pr[∩_{i∈I} E_i].

If B_d<1, there is a deterministic polynomial algorithm constructing an actual e miss. The simplest d=1 test is

    2^{-rank(M_T)} + Σ_{C consistent} 2^{-rank(E_C)} < 1.

To prove, define the pointwise integer cost f_d(z) by the same finite alternating sum of event indicators. When s events actually occur, f_d(z)=0 for s=0, and for s≥1 the binomial identity gives f_d(z)=1+binom(s−1,d), so it is ≥1 in every bad case. Thus f_d is always nonnegative. Its expectation on uniform z is B_d. Fix the p bits successively, maintaining conditional expected cost ≤ its prior value: at least one of the two options is no larger than their average. Intersect each simultaneous affine system with the already fixed bits before computing its conditional probability (rank on the remaining coordinates). When all bits are fixed, the integer f_d(z)≤B_d<1, hence no event occurs. Therefore b(z) satisfies H and changes at least one target name. Execute the checked D260 rewrite to G and pull back its actual missed answer. State count, raw length, deadlines and the original successful trace are unchanged; the analysis is external, not free on the native tape.

For fixed d the total number of systems is O((|H|+1)^d), and conditional expectations require p stages. Exact denominators divide 2^p, so comparisons require only polynomial bit lengths. The supplied affine family can be the full Boolean cube (M identity), or restrict changes to chosen directions. It need not consist entirely of valid assignments; the algorithm finds one. No SAT solver or witness guess is required. If T empty then E_0 is certain and B_d≥1, so the test correctly refuses. If d grows with input length the bound is no longer guaranteed polynomial.

## PI-173b · Necessary rank-coverage obstruction for surviving actual incumbents

If an actual demand-one PI-170 diagnostic at this horizon avoids all such extractors, then for every explicitly tested affine direction matrix and fixed odd d, the computed B_d≥1 (unless the earlier procedure already returned its original e miss). In particular, on an identity restricted to a chosen set of exposed names, each potentially false fixed clause contributes 2^{-r} where r is its number of distinct variable coordinates among the chosen names and all constants outside those names already fail the clause. A fixed tautology never contributes. Thus the fixed-sign clause system must have enough weighted rank coverage to meet 1-2^{-|chosen targets|}. This is a concrete obstruction tied to an actual trace and its fixed sign tests, not a general assertion about intrinsic SAT tensor rank.

Odd d=3 can improve the basic union-sum bound: intersecting violation events may overlap strongly, and exact pair/triple affine ranks can certify coverage strictly below one though the sum of individual probabilities is ≥1. The order-d sufficient test is not necessary for a witness: a union-bound failure can arise from overlap without all assignments being blocked. The problem of finding a useful matrix or proving such coverage cannot hold for every actual trace remains open. Compare D260 single-bit blockers and tractable fixed cores; this adds a deterministic certificate for wide clauses using explicit affine intersection geometry. It does not infer uniformly many trace-free signs or solve arbitrary fixed-core SAT.

Finite control `experiments/affine265.py` checks exact rank probabilities, conditional expectation and the odd Bonferroni integer upper-bound identity on random small Boolean affine events. It tests the combinatorial component, not the original v1 trace proof.
