# PI-154 · Measure the width during delivery

Cycles 163–168, PI for R and X. Exact marked [v1](../results/Z/cycle32.md), inclusive Q and any verifying answer. Compare [R129a](../results/R/cycle129.md), [PI-134](passive120.md) and [A167](../results/A/cycle167.md). This controller can abandon the original computation on an offer. The transfer must account for old successes.

## Result

Let the first physical right scan on any positive word have T completed updates, l≤M bits already emitted and arbitrary work contents and positions. Assume a period-p row satisfies all clauses, l≤v for maximum name v and its first l bits agree. For any positive unary U there is a continuation completing its v-bit truncation and accepting in at most

    n + 2 + Σ_i floor(i/U) ≤ n + 2 + floor(n/(3U))

further updates, counting i once per literal occurrence. State cost is polynomial in p+M+U and the number of supplied rows. A wrong length, hidden wall test or unpaid step refutes the bound. Add T when testing the deadline.

## Reverse scan

On the pending right-sentinel row move left, overwriting the current cell of one work tape with a base marker. Record the running maximum in quotient and remainder form. Its quotient q is the distance from the base to a tip marker. Strictly internal cells are marked interior. With q=0 only the base exists. These are three native symbols. The remainder r and the zero-quotient flag are in control. The other tape stays unchanged.

Read each token backwards on three input moves. In this direction a literal starts with a terminator and ends with a sign. After j strokes the work head has advanced j div U from the base and j mod U is known. On completing the next stroke test whether j equals the current maximum. The tip (or base in zero mode) tests quotient equality. Then compare the remainders. Only equality grows the maximum by one. Update r accordingly. On a quotient crossing move right by one. When growing past the tip write interior unless at the base, and flag a new tip to overwrite any old content on arrival. This is done on the next data bit, which exists because the sign follows. On sign completion reset the partial count. Hold the next input position and move left to the base, preserving the tip. Use the base scan itself to process the pending input. This costs exactly floor(i/U) extra moves and no origin test.

Suppress the first l unit increases. Issue the next periodic bit on each subsequent increase, starting at address l+1 modulo p. The maximum grows by at most one on each stroke, hence the emitted suffix has exactly v−l bits. Accept at the left wall after all returns. This includes the empty word. There are n data moves and two sentinel actions besides the resets. Fill all 36 rows per state and charge the marker, widened destinations and shifted halts. No future work contents are promised.

## Old successes

[A167b](../results/A/cycle167.md) checks the periodic row by residue on the actual clauses. To test l≤v keep the forward maximum capped at M, freezing on an active index reaching M, since the underlying signed run then has at least M strokes. On an old success l≤v holds anyway.

Thus any old success lost by this service has T>Q(n)−n−2−floor(n/(3U)). This is a lower bound on first arrival. For the timely branch of [E166b](../results/E/cycle166.md) and n≥N, T≤Q(n−3)−1+n. The gap Q(n)−Q(n−3)=6n+3 pays the service even at U=1. See [PI-155](fork170.md) for simultaneous choices. The [controls](../experiments/frontier163.py) test the arithmetic and service logic. This external argument does not force a verified periodic row.
