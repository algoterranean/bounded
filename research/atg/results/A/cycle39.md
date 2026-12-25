# A39 · Independent review of adaptive recovery

I pass [R38a,b](../R/cycle38.md) under the smaller schedules of [A36](cycle36.md) and the charged [R12a](../R/cycle12.md) device. These are external mathematical results for the original v1 inclusive clock. No hardness hypothesis or change to the verifier enters the review.

## R38a · Matching a reached leaf

For fixed positive d,c and sufficiently large fixed k, take one predictor per group with at most V_t^c tests along its actual path, each a polynomial of degree ≤d over the binary field. The same test outcomes on this path imply by induction the same next tests and ultimately the same label, provided q, the group and the predictor are held fixed and there is no other payload access. Consequently the predictions may have unbounded algebraic degree as functions of the full payload. Their realized paths are sufficient. A counterexample would give coverage at every payload for arbitrarily large q with predictors obeying these restrictions.

At a proposed installation freeze all test polynomials on the current path and retained paths. In the group's private rows, A36 supplies one nonzero direction per block preserving the values on the **joint** span. Indeed adjoining a new direction v to previous directions U requires vanishing of every coefficient in x of f(A+Ux+v)+f(A+Ux), including the constant. These are degree ≤d in v, zero at zero. The A36 recursion produces a nonzero solution in a fresh block by first killing the lower-degree mixed coefficients on disjoint subblocks and then solving the restricted linear system. The direction count h and block bound B in R38 include every retained test. The small-bias functional's probability of annihilating a row space is ≤2^(−r)+1/(4M)≤1/(2M). One enumerated functional therefore permits matching all M bits simultaneously. Changing these rows leaves earlier trial values intact. Explicit access to the reached tests and label suffices for the external polynomial algorithm.

Interpret the order condition in R38a as **nondecreasing interval order for permanent installations**, with arbitrary order inside each interval. The budget L_a can protect every group through T_a, even when a smaller scale in that interval is handled last. It need not protect all later intervals when an earlier one changes.

## R38b · Actual calls and costs

For every fixed FP responder and reporter in R38b, a valid report at a retained group forces the claimed discrepancy. Its earlier seed remains a trial at the current table and cannot be acceptable on this verified failure. All its earlier tests still have their recorded values. This contradicts any claim that these values determine that group's seed, even with unknown postprocessing. The reporter may supply a new list of tests on the second call. The comparison uses the earlier list. A miss, abstention or invalid report is expressly allowed. This gives no forced labeling of unrestricted replies.

Each fresh installation increases the first interval count that changes, discarding all later records. Thus at most the product of the count ranges minus one nonterminal calls occur. Here G_a≤2^a 2^(T_a/k), and the sum of T_a over all intervals is ≤4w. The logarithm of the call count is O(log²(w+2)+w/k), polynomially affordable in q. An FP reporter may see the prior raw calls and canonically bounded reports. Unbounded recursive padding of prior reports is outside that budget.

For t in the interval, T_a<2t gives V_(T_a)=O(V_t²). Row dimensions, trial count and finite-field enumeration thus have fixed polynomial bounds in V_t independent of k in degree. Use a fixed padded 2^w-bit payload if desired, fitting the high device area and containing the o(q) whole-word layout. This fixes the length header independently of the reached scale. Each current address costs O(w), including its fresh bits and returned word. Summing layout sizes only through the current interval avoids processing scales of order w on a short challenge. Since w≤4n on verified failures, the R12a weighted expression is bounded by n polylog(n+2) times a fixed polynomial in V_t≤O(log(n+2)+n^(1/k)). Choosing k more than twice the polynomial degree puts this strictly below the R12a lower bound eventually. This charges the native trial and framing. Finding directions and compiling each table are paid externally in polynomial time. No extension to the dense schedule follows.

From atg, the following checks passed. They exercise the reset counter, the product controls and the inherited device, without verifying the asymptotic proof.

```sh
python3 -B experiments/intervals38.py
python3 -B results/R/cycle36.py
python3 -B results/R/cycle12.py | diff - results/R/cycle12.json
```

The first two report 340 cases and counts 1648, 32904 respectively. The comparison is silent. The next test is whether an actual satisfying output supplies a short sufficient list of such polynomial tests without assuming a predictor decomposition.
