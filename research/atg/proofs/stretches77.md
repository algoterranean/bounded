# PI-101 · A consequence for ordinary SAT instances of proving the prefix sentence

Cycle 77. PI. Compare [PI-90](intervals69.md), [PI-97–98](prefix74.md), [Z75](../results/Z/cycle75.md) and [D73](../results/D/cycle73.md). Conditional theorem about the specific Learly. It is **not** an unconditional SAT lower bound. It does not follow here from a proof of L₂.

Let B consist of U, all universal closures of standardly true bounded formulas of the original PV language and full bounded induction in that language. This covers the bounded induction hierarchy of PI-89. For any fixed nondecreasing time-constructible integer g with

    g(x) ≥ (x+2)²,        log₂ g^⟨j⟩(m) = o(m) for every fixed j≥1,

where ⟨j⟩ means composition, consider this statement.

**If B proves Learly**, then there is a fixed J≥1 such that for every sufficiently large integer m there is a satisfiable v1 word F with

    m ≤ n=|F| ≤ g^⟨J⟩(m)

for which no valid native table of at most floor(log₂ g(n)) raw bits produces a verified assignment through g(n) updates. The table can be selected after seeing F. The clock in this *consequence* is g(n). The premise concerns the particular exponent-quantified prefix formula. Nothing is claimed about extracting the correct F efficiently. A counterexample requires a proof in B and arbitrarily long good stretches for a qualifying g.

For example, take g(x)=2^(ceil(log₂(x+2))^c+2 ceil(log₂(x+2))) for fixed integer c≥2. Each fixed iterate has logarithm bounded by a fixed power of log(m+2). Thus a proof would rule out even quasipolynomial SAT algorithms. The proof also handles the larger fixed constructible tiers of [Z75c](../results/Z/cycle75.md) with integer roundings and the indicated growth.

## A decision algorithm correct on an entire stretch

Suppose the conclusion fails. Choose increasing m_j such that at every eligible length in [m_j,g^⟨j⟩(m_j)] every positive has one short successful table. The sequence need never be recognized. On input a word of n bits, compute g(n), enumerate all descriptions through the bit bound, simulate each for g(n) steps and verify the actual answer. Accept on any verified hit. There are fewer than 2g(n) descriptions. All copying, parsing, simulation, verification and clock construction cost a fixed polynomial in g(n). This always rejects negatives and is correct on the entire indicated stretch. For short queries use tautologies to pad to at least m_j, with linear overhead in the sum of the query size and m_j. All compiled queries below are well-formed. On malformed inputs one can reject first.

## Uniform bounded evaluation, including all candidate values

Call a time bound available if it is at most g^⟨r⟩(m) for some fixed r eventually. All inputs include 1^m. Polynomial overhead, fixed compositions of g, and construction of a unary upper bound of this form preserve availability by monotonicity, the quadratic lower bound and time constructibility.

For each fixed bounded PV formula and each fixed r there is a deterministic algorithm with available time, correct simultaneously on **all** parameters of bit lengths at most g^⟨r⟩(m_j) for all large j. Construct it by external induction on syntax. Atomic tests and term guards have polynomial cost in the parameter widths. All values permitted to a bounded variable have widths majorized by one larger iterate. Complement and Boolean combinations are immediate.

For an existential use the inner algorithm on that larger box. Build the ordinary SAT instance for its deterministic acceptance on a free witness with the bound and any prefix constraints checked. Hardwire the parameter values and unary m. Supply a fixed sufficiently high iterate as the simulation length. A clocked computation unrolled to gates, unary names, output check and padding to at least m still use only available size and time. The compiled size is within the stretch eventually, since it needs just a fixed number of iterates independent of j and the particular parameter values. The stretch decision procedure gives exactly the required truth bit. Outside the stretch cap every simulation and use defaults. Sequential prefix questions give an actual bounded witness with the same available-time property, since there are at most an available number of bits and each question uses the same upper size. This induction uses no oracle and no precomputed advice about a stretch.

## Transfer and contradiction

Take an ultrapower along the m_j. Retain all values of fixed deterministic unary generators of available time, closed under FP composition. Truth of all bounded PV formulas agrees on the retained parameters. Indeed the preceding algorithm supplies ambient witnesses or dual counterexamples inside the hull, and induction on formulas transfers truth. When the relevant index bound b is itself a number with an available bit length, an adjacent induction violation can also be found by bisection using |b| calls to a common truth algorithm. This proves all the required induction instances, or use bounded agreement directly with the step universally restricted to the failed interval. Thus the hull satisfies B.

Choose the ordinary fixed universal table from PI-97 and k=m. For each generated good pair separately the dovetailing time is polynomial in m, the generator time and the word length. A clock of one sufficiently large fixed iterate length is in the hull. By the hypothesis on that iterate it is below 2^m eventually. It certifies a successful prefix, so the hull refutes Learly. Contradiction.

The same proof works for B with a fixed standard language of additional deterministic operations if every atomic test, composition and term length admits the indicated uniform bounds and the original induction and closure language is retained. No unbounded induction is used. For the search conclusion, a fixed conventional machine can be compiled with polynomial overhead into the native model. For any fixed quasipolynomial time bound choose c high enough to absorb that overhead. The contrapositive gives a conditional nonproof even if P ≠ NP and SAT has such a slower solver. No existence of such a solver is assumed here.

## PI-102 · Ordinary decision SAT for every bounded level, with unknown runtime

A second route combines [D76b](../results/D/cycle76.md) and the preceding box construction. Here the solver may vary with m. No constructibility assumption on its running time is needed.

Let p be a deterministic machine description for conventional binary SAT decision with explicit yes and no outputs. Let T_p(N) be its worst running time through length N, infinite on any nonhalting input in range. Put G_p(N)=max((N+2)²,T_p(N)). The following consequence concerns B as above, including the entire bounded hierarchy.

If B proves Learly then there is one fixed integer d≥1 such that eventually for every m, no p of length at most floor(log₂ m) has both

    G_p^⟨d⟩(m) ≤ 2^m
    and correct SAT decision through length G_p^⟨d−1⟩(m).

This is a lower bound on a **fixed iteration** of a quadratically padded time function. It is not a lower bound of 2^m on a single run. For example, if a proof exists, each fixed correct solver violates the displayed time inequality eventually for this same d. The conclusion is stronger than just excluding globally quasipolynomial decision. It even allows replacing p at every tested m.

Suppose otherwise and choose increasing m_j with associated p_j satisfying both requirements for d=j. In this proof abbreviate G=G_(p_j), m=m_j pointwise. Retain equivalence classes of values computed by one fixed machine on (1^m,p_j) within G^⟨b⟩(m) for a fixed b eventually. The machine need only halt eventually along the sequence. Complete its value with zero at any exceptional index where undefined. The bound G is entirely external. Composition with any PV operation and all fixed polynomial overheads are absorbed by a fixed number of extra iterations.

### Discover a safe simulation time by asking about timeouts

For each fixed bounded predicate there is a deterministic algorithm with inputs (1^m,p_j,parameters). For each fixed b, eventually it is correct on every parameter tuple of widths at most G^⟨b⟩(m), and its runtime over the entire box is at most G^⟨c⟩(m) for another fixed c. The algorithm does not know b,c or G. The base, Boolean combinations, bounded widths and complement are as above.

At an existential step include its guard in the computation on a fixed polynomial witness field with lengths, with overflows rejected. Apply the inductive estimate on the larger box by raising b a fixed number of times. For t=1,2,4,…, compile the question whether **any** field makes this inner deterministic program fail to halt within t steps. Hardwire 1^m, p_j and the other current parameters. This is an ordinary polynomial-size SAT question in t plus the input size. Simulations of p_j inside the inner deterministic algorithm are plain machine transitions and are included in its time. No oracle gate is used in the compiled computation. Ask p_j on that question. When it says no, ask the corresponding accepting-history question at that same t.

The induction hypothesis bounds all inner runtimes by G^⟨c⟩(m) on that box. For **every** power of two through twice this bound, query lengths, construction costs and trial counts are bounded by one fixed further iterate G^⟨s⟩(m). For j>s+1, p_j therefore halts and is correct on every such question with cost at most G^⟨s+1⟩(m) before simulation overhead. It follows that the loop terminates by the tested range and returns the correct existential bit. This avoids assuming correctness beyond the horizon in order to bound the horizon. The same queries with prefix guards give witnesses within another fixed iterate.

The hull agrees with the ambient structure on bounded formulas by those witnesses, and satisfies bounded induction by bisection. For a generated good pair the table of PI-97 can simulate its generator with p_j literally included in an emitter description of O(log m) bits. The shortlex index is polynomial in m. It tries unary m and this description within a stage polynomial in m and the actual generation time t. A generator in the hull can count t and build a buffer of length (m+t+n+2)^C for a sufficiently large constant C depending on the fixed algorithm. This is within some G^⟨a⟩(m), hence within 2^m for all sufficiently large j. With k=m we have the same contradiction to Learly. No algorithm for choosing good m_j or p_j is needed.
