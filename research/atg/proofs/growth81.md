# PI-106 · What proving the full clock would force about SAT running time

PI, Cycle 81. Ordinary v1. A conditional theorem from a proof with a contrapositive nonproof test. Use [PI-96](dialogue73.md), [D73a](../results/D/cycle73.md), [R79c](../results/R/cycle79.md) and [PI-105](advice80.md). Put L(k)=log₂ log₂(k+4).

## A proof with r attempts

For any fixed r admitting a winning full-clock dialogue in the true universal theory U, put d=r−2≥1. For each sufficiently large k one can print a positive F and its assignment in time 2^O(k^(d+1)L(k)) such that

    40 k² log₂² k ≤ n=|F| ≤ 2^O(k^d L(k)).

For each fixed deterministic multitape procedure and all sufficiently large k, no auxiliary string of b bits, even dependent on this F, gives a verifying answer in t steps with

    b + log₂(n+t+b+2) ≤ (k−C₀)log₂(n+2)

for a sufficiently large absolute C₀.

Use the PI-96 printer on the fixed D73a universal table. Since |k| is logarithmic, its time t₀ has log₂(t₀+2)≤C k^(r−1)L(k). The table replays this particular printer, so D73a(3) gives

    k log₂(n+2) ≤ log₂(t₀+2) + O(log₂(k log₂(n+2))).

Since n cannot exceed the printing cost, the additive term is O_r(log k). Dividing by k gives the upper endpoint, saving one power of k over output length alone. R79c gives the lower endpoint. For the auxiliary-input claim D73a(2) loses a polylogarithmic factor. Under the proposed saving its logarithm is O(log k + log log(n+2)). Since log k=O(log n), taking C₀ sufficiently large proves the exclusion. Thresholds may depend on the procedure.

## Even nonuniform provability would imply a time separation

Let B be T plus all true universal closures of bounded PV formulas, optionally with full bounded induction. If B proves L*, then for **some** standard d≥1 the same bounds on n and exclusion of auxiliary strings hold eventually at every k. No uniform printer is asserted here. Indeed PI-104 gives the length bound b_d at the same fixed universal table. No upper bound on generation time is needed. The induction option follows by PI-95.

For large n put f_d(n)=(log₂ n / log₂ log₂ log₂ n)^(1/d). Every such word has k≥c f_d(n) for a fixed c>0. If k≥log₂ n this is immediate, and otherwise L(k)=O(log log log n). Every fixed correct deterministic SAT decider must have worst time through width n at least n^(c' f_d(n)) on such lengths for sufficiently small c'>0. Recover an assignment by deciding successive greatest-name restrictions. Only polynomially many v1 queries of length ≤n occur. Ordinary encodings can instead be used with fixed polynomial translation overhead and width n^C, reducing the constant and applying the lower bound at the translated width. Simulation takes a fixed polynomial in n plus maximum query time, contradicting the auxiliary-free exclusion if c' is small enough. Thus SAT cannot have time n^o(f_d(n)).

If SAT has a deterministic algorithm of time n^((log n)^o(1)), B cannot prove L*. With P ≠ NP this gives independence of L* in B and its listed subtheories by soundness. This extra upper bound has not been obtained from P ≠ NP. We infer neither PV₁ ⊬ L₂ nor exclusion of all quasipolynomial algorithms. Three proposals give d=1, four give d=2.

PI-101–102 use successful prefixes and an iterated function. Here the conclusion concerns individual hard words at a fixed table with full deadlines. A counterexample needs a proof and a violating algorithm or failure of the printer bounds. See [finite controls](../experiments/repair78.py). No priority is claimed.
