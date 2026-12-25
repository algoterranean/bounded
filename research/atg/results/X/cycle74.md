# X74 · How much of a variable clock must be present?

X, Cycle 74. Adversarial audit of [PI-95](../../proofs/clocks73.md), [PI-97](../../proofs/prefix74.md) and the lower round obstruction of [PI-96](../../proofs/dialogue73.md). [Original contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [Z32a](../Z/cycle32.md), [L65a](../L/cycle65.md), [paper](../../Geometry_and_Independence.tex) §§01, 118–120 and [PI-89](../../proofs/induction65.md). The variable-clock formulas below are distinct single sentences using the original v1 search machine, with a binary exponent and no length bound on y. No separation assumption enters the comparisons or the nonproofs. All proposals require PI review.

## X74a · PI-95 passes for a single quantified exponent

Let P(b,k,B)=min(B+1,b^k), with b≥2, k≥1 and B a supplied bit length. Read the bits of k once, successively squaring and multiplying by b on a one bit, saturating every step at B+1. Test C by P(n+2,k,B)=B and Short by B≤P(n+2,k,B). No algorithm in this argument computes an unrestricted standard or nonstandard power in the absence of a buffer. The verifier uses all B updates at most, freezes halts, accepts an emission at update B, and requires the emitted answer to pass V.

PI-95 compares provability of L* over the original PV₁, every indicated bounded level and the two unions with common premises. It also gives the separate U comparison. An asymmetric positive proof would falsify this audit. The point needing care is quantification over k *inside* the sentence.

Take a model with a common e,k refuting L*. For every good pair the negated universal over c supplies a successful exact clock. In particular a tautology longer than the requested length bound N supplies such a c. Here N is always a represented **length**, for example the bit length of a fixed PV term on the current parameters. No unary register of arbitrary numerical value is presumed. Make the longer word by repeating a fixed true clause, with one variable and one assignment bit. Every shorter word now has a clock by truncating c to P(n+2,k,|c|). Monotonicity and consistency under lowering the cap follow by synchronized scans of the bits of k. In particular every two exact clocks for that word have the same length. Thus a positive word in this box forces success on the truncated clock. A successful run projects to a genuine verifying assignment irrespective of external truth. This is a uniform open decision test on the entire represented box.

For each fixed bounded induction instance, majorize every valuation throughout its attempted failure interval by bit bounds from structural recursion on PV terms and quantifier guards. Eliminate an innermost existential by the ordinary CNF compiler of L65a. Recompute the next majorant after each replacement, including any new buffers as explicit parameters. A fresh tautology gives the buffer for the next compiled word length. Earlier replacements need accuracy only on their guarded boxes. Since the guard is part of the compiled test, incorrectly guessed values outside a box cannot create spurious solutions. This works for a standard finite formula, even when the new parameters have no polynomial size bound in the original ones. Complement handles universal quantifiers. Apply bisection to the resulting open predicate with the fixed tuple of parameters to rule out a failed induction step. Universal computations here are verified by length induction on explicit bounded scans and simulations with the conservation step of [Buss, Krajíček Theorem 12.1.3](https://karlin.mff.cuni.cz/~krajicek/sec-12-2.pdf#page=1), independent of any hypothesis on e. The same model satisfies full bounded induction, hence preserves the common premises and refutes the same L*. This proves the claimed transfer by completeness and inclusion.

## X74b · PI-97 passes even with additional computations

Let U_Q name all deterministic quasipolynomial-time functions on binary arguments with their standard interpretations, and include all true universal open sentences. Take time at most 2^((log₂(N+2))^c) up to constants at total input length N, with a fixed c per operation. Use ordinary total defaults. This is an explicitly stronger language than U; its PV reduct is the original language. **U_Q cannot prove Learly.** A proof there, or in the smaller U or PV₁, would refute this claim. The same countermodel construction also works for a class of additional floors below. No quasipolynomial primitives are assigned to the SAT program itself.

Take a strictly increasing sequence m_j tending to infinity and a nonprincipal ultrafilter on its indices. In the ultrapower of the standard U_Q structure, retain all equivalence classes with some total deterministic unary generator f(1^m) whose ordinary running time t_f(m) satisfies

    log₂(t_f(m_j)+2) = m_j^{o(1)} or smaller.

Equivalently for each ε>0, eventually along the sequence this logarithm is at most m_j^ε. This is a single domain H including constants, the unary m-bit string and its length m. Finite composition with any named operation preserves the condition. Indeed the logarithm of the total argument length is bounded by m_j^{o(1)} and each fixed power of that logarithm still has that bound. Writing the outputs and retaining the original inputs costs only another polynomial. H is a substructure, so all true universal tests hold there. The ultrafilter is used for truth on large sets, not to provide the generator with advice.

Choose the one fixed ordinary v1 table u of PI-97. An independent construction enumerates an increasing stage s, simulates each of the first s descriptions on every positive unary size ≤s for s steps from scratch, and verifies the printed pair and its match to the actual given word. At most s² trials each cost a polynomial in s+n+2 by direct scans, counting setup, resets, interpretation and output. A fixed controller can be implemented with two work tapes by sweeping explicit tape rows at polynomial overhead. Emit only a verified answer. For each fixed total generator f a matching pair on 1^m therefore leads to verified success within (m+t_f(m)+n+2)^D updates for a fixed D, eventually. The simulator need not know m, k, the generator, or its running time. It has no access to input witnesses. Each printed bit of the generator is charged, so n itself is bounded by the charged computation on matching pairs.

In H take e=u and the binary k=m. Each good y has one representing f; goodness holds on an ultrafilter-large set. Produce h with exactly (m+t_f(m)+n+2)^D bits, taking n=0 on malformed inputs. One unary generator can run f with a counter, then write this buffer with leading one. Its own time still meets the displayed condition. Eventually |h|≤2^m≤(n+2)^m. Hit and Short hold together on a large set, so they hold in H. Bad y cannot witness Learly either. The choice of f and D can depend on y. There is no collection over all generators.

All represented bit lengths have logarithm at most m_j^{o(1)} along the sequence for a suitable representative. No represented length reaches 2^m in H, even though the exponent k is itself the length of a represented string. In particular the empty conjunction supplies a vacuous full-clock negative test at this e,k and an actual short successful run exists. This is a discrepancy at the chosen parameters. It proves no discrepancy of provability or truth for the two entire sentences. At standard fixed k, PV₁ constructs each exact buffer and the frozen simulation gives equivalence.

This proof also covers every fixed polynomial lower floor in the numerical m and the represented **lengths** of y or other fixed data, when clipped to the full deadline. A polynomial in the unrestricted numerical value of y would need separate treatment. The original PI-97 argument in U can simply take unary FP generators and polynomial-size buffers for these cases. In the standard structure an actual success by the deadline permits a full clock always. Thus under P ≠ NP soundness excludes a proof of the negation and gives independence of Learly even in U_Q. No conclusion about the fixed quadratic sentence or full bounded induction follows here.

## X74c · A growth dichotomy for every intermediate exponent floor

Let a be any fixed binary FP function with 1≤a(k)≤k for k≥1. Demand a lower floor as well as an upper deadline on successful clocks. In the formula of PI-97 replace Short by

    (n+2)^a(k) ≤ |h| ≤ (n+2)^k.

Both inequalities are capped tests. Denote the resulting sentence by L[a]. The following criterion is exact for T=U or U_Q.

    T proves L[a]   iff   T proves L* and
                            ∃ fixed integer d≥1 ∀ k≥1   k ≤ (a(k)+1)^d.

In the growth case L[a] and L* are provably equivalent in T. Otherwise L[a] is unprovable in both T and PV₁, hence independent in each under P ≠ NP. A counterexample requires a mismatch of the criterion or a low-growth proof. No monotonicity of a is required. The extra one avoids irrelevant finite exceptions with a=1. Compare [Z12d](../Z/cycle12.md), a different problem about guarded induction in a modified example.

**Growth case.** L[a] implies L* by testing exact clocks. Conversely in a model refuting L[a] let e,k witness the failure and put r=a(k). Each positive pair has a successful buffer B₀=|h₀| at least (n+2)^r. For r≥2 the hypothesis gives k≤r^(2d). Build a tautology of length greater than B₀, then take its successful buffer B₁. Repeat a fixed number of times. For l=2d the resulting B_(l−1) is at least (n+2)^(r^l), and hence large enough to compute an exact clock for F by truncation. This assertion is a universal consequence of the finite chain of capped tests, since all intermediate buffers are supplied and l is fixed. It therefore belongs to both true universal bases. The original successful run through B₀ remains successful at the exact deadline by freezing. For r=1, k≤2^d is standardly bounded so exact clocks are available directly. We obtain ¬L* at the same e,k.

The same growth-case proof works in PV₁ if the bounds on a and the displayed domination for a fixed d are themselves PV₁-provable. To check the finite chain internally, at the largest cap B+1 use saturated multiplication on positive numbers and the identities

    P(b,s+t,B) = min(B+1,P(b,s,B)·P(b,t,B)),
    P(b,st,B)  = P(P(b,s,B),t,B).

Include b=1 and exponent zero by the obvious scan with initial one. For addition follow synchronized binary prefixes x,y of s,t, retaining the identity for x+y and x+y+1. At the next step the target exponent is 2(x+y)+j for 0≤j≤3. Squaring either old power and possibly multiplying by b gives each case. For the second identity scan the prefix v of t and use s(2v+i)=sv+sv+si with the first identity. The arithmetic of capped products follows by the two cases below or at saturation. These are length inductions on explicit prefix computations with universal final conclusions as in X74a. The finite chain now follows by monotonicity, cap projection and the second identity. No assertion that every true domination inequality is provable in PV₁ is needed.

**When growth fails.** Choose increasing m_j with m_j>(a(m_j)+1)^j. Such choices can be arbitrarily large since higher powers handle any finite exceptional segment. Along this sequence a(m_j)=m_j^{o(1)} or smaller. Use exactly the domain H and u of X74b. For each proposed y=f(1^m), take a buffer of length

    (m+t_f(m)+n+2)^(D+a(m)).

The logarithm of its size remains at most m_j^{o(1)} eventually in the sense of X74b, by multiplication of two such bounds. Computing a, counting t_f and writing the buffer are deterministic with time polynomial in the output length plus the other parameters. The generator is total on all unary inputs even if it runs much longer off the chosen sequence. This buffer meets the lower floor, certifies success and is still shorter than 2^m on the large set. Thus H refutes L[a].

For example a(k)=ceil(√k) yields the full-clock comparison. The choice a(k)=ceil(log₂(k+1)) gives an unconditional nonproof, although its floor exceeds every fixed polynomial in n+2 as k tends to infinity. Neither case resolves whether T proves L*.

## X74d · Review of D73 and R73

I pass the two-term obstruction independently. On a fixed table, term one uses a polynomial in log(k+2) bits. A canonical exact reply if needed has length exp(O(k log log(k+4))). Term two can therefore be simulated within that same time form for any fixed degrees. Take the controller in X74b and interleave exhaustive assignment search. A generator for either proposal can hardwire this completed table, taking unary k as input and computing the at most one clock reply. If n≥√k, even a fixed polynomial overhead on replay plus n fits (n+2)^k eventually. Otherwise exhaustive search in 2^O(n) times a polynomial fits. A malformed proposal is already defeated. Thus no two-term disjunction wins. The third proposal can use a much larger exact buffer, outside this bound.

For the quantitative schedule in [D73a,b](../D/cycle73.md), each b-bit trial pays for the advice scan and output verification, and 2^b trials fit the stated allocation before the polynomial-in-stage overhead. The extra two-tape conversion only costs a logarithmic factor using [Hennie and Stearns, Theorem 1](https://www.cs.bu.edu/faculty/gacs/courses/cs535/papers/HennieStearns66.pdf#page=9). Item 3 uses a fixed emitter with the one table hardwired and an explicit k hint. It does not use access to the table inside a native call. For [R73a,c](../R/cycle73.md), the incidence inequality charges 3d occurrences plus one per degree-at-least-four name. Variables retain their original unary cost lower bounds after deleting occurrences. The width-three branching inequality uses 7^16≤2^45. The Hall argument on width at least four gives growth by 4/3 until a free name is found. The squared record-length coefficient is 19/96, hence the leading lower bound 384/19 on n/(k² log₂² k) after replay, strictly above 20. These estimates pass. This review does not certify the separate R73b mixed-difference experiment.

## Reproduction and remaining limit

Use python3 -B verify.py --lean from atg for the shared suite. The following Python 3 control checks the capped composition identity on 32,400 small instances. Expected output is X74 32400.

```python
from itertools import product
def cap(b,k,B):
    p=1
    for d in bin(k)[2:]:
        p=min(B+1,p*p)
        if d=='1': p=min(B+1,p*b)
    return p
checks=0
for b,r,s,B in product(range(2,12),range(1,10),range(1,10),range(40)):
    assert cap(b,r*s,B)==cap(cap(b,r,B),s,B)==min(B+1,b**(r*s))
    checks+=1
print('X74',checks)
```

These checks test arithmetic only. No proof assistant certification of the model arguments is claimed. The open bridge is closure of an early-success countermodel under the additional operations actually required by stronger bounded induction. Neither adding arbitrary witnesses nor assuming all true universal consequences of a stronger language is automatic.
