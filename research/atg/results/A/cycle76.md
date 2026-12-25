# A76 · Audit of guarded domination, shared advice and clock dialogues

A, Cycle 76. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [PI-100](../../proofs/floors76.md), [X74c](../X/cycle74.md), [L75c](../L/cycle75.md), [PI-96](../../proofs/dialogue73.md). No complexity premise. A76a,c,d use varying binary exponents with supplied clock lengths. A76b uses ordinary quadratic v1 and all marked lengths including zero. The transfer results concern positive provability.

## A76a · Guarded domination

I pass PI-100, with the following explicit audit conventions. Put r=a(k) and write B(d)=(k+2)^((r+1)^d), using B_i=B(d_i) only for indices of the disjunction. The final guard is B(d), not B(d_d). All comparisons involving B are capped at a supplied length plus one. The claim is the equivalence of PV₁ provability of L[a] with PV₁ provability of L* and of some D_d for fixed d≥1. Its negation would separate those conditions for an admitted floor.

* In a countermodel to L[a], the empty positive input supplies length ≥2^r>k. A further shift makes length k+2 available. For r=1 the bit-length bound implies k=1. For r≥2 iterate the tautology response 2d times. Starting at k+2, since r²≥r+1, this supplies a buffer at least B(d). If D_d holds then k≤(r+1)^d. Starting at any n+2 the same iteration supplies an exact upper clock by truncation. For a good target use the successful run on that very target and freeze it to the upper clock. The tautologies provided size, not a solution on the target.
* In the reverse direction fix d₀=1. After d₀,…,d_{i−1} are fixed the generator for term i has fixed syntax. It need not compute d_i or predict the final guard. Its input 1^k, binary conversion, earlier clock buffers and current pair fit polynomial time in B_{i−1}. Thus the cost of the designated dovetail stage, all earlier stages, initialization and any earlier verified win fit B_{i−1}^{C_i}. Increase C_i also for n_i+2 and any small values. Crucially C_i is independent of d_i. With Δ=d_i−d_{i−1}, 2^(Δ−1)≥C_i gives (r+1)^Δ≥C_i(r+1), so B_i≥B_{i−1}^{C_i(r+1)}. This covers both replay and (n_i+2)^r.
* For final d≥d_last+2 and r≥1, (r+1)^(d−d_last)≥r+2. Hence if k>(r+1)^d then B_last≤2^((r+2)(r+1)^d_last)≤2^k. In particular each B_i is at most (n_i+2)^k. This comparison requires only monotonicity and power composition with the common cap. Computing 2^k as an actual unrestricted output would leave a gap. Each good proposal is defeated on a valid response of length B_i, and each malformed proposal loses already.

**Formal replay.** Use an implication with free k,z guarded by |z|≥B_i. This bounds even the unary k and the designated generator's stage by |z| after increasing the constants. The simulator u can enumerate descriptions by binary index and reset from the actual input between trials. For the proof, use total PV computations on all arguments with truncation if writing any required tape would exceed its explicitly allocated polynomial width in |z|+|k|+2. Bad buffers make the implication vacuous. On good buffers the fixed generator emulates the PV term by its defining graph, including every recursion prefix and its output width. The universal interpreter simulates the fixed generator by one finite transition table with fixed offsets or delimited rows. The invariant at transitions of the designated trial is equality of the reconstructed state, scanned fields, simulated tape contents and output prefix to the direct computation. At the end of any earlier trial one either has a verified earlier answer, or returns to the clean start. In a frozen accepting branch retain the actual earlier verified output. Every relevant trial and stage has an explicit polynomial rectangle. The invariant can be expressed by sharply bounded tests of their successive rows, with induction on polynomially many indices using a clock of polynomial bit length. This is the computation argument of [L65a](../L/cycle65.md) in S¹₂(PV), followed by conservation on the universal conditional, never on L[a]. An exact length B_i is obtained by cutting z. The estimates are existential in the choice of a fixed simple simulator, not a claim about provable timing for every extensionally equal implementation.

## A76b · One shared pair in ePK

I pass [L75c](../L/cycle75.md) under its stated deterministic graph bridge. A discrepancy would separate PV₁+J provability from polynomial-size ePK proofs with one shared pair Y per length, some fixed prefix and fixed polynomial exponents. Reconstructing the forward direction, use [PI-99](../../proofs/catalogue75.md) to obtain F and R with the bare proof of the success implication. The graph of R together with its computed failed-or-not trace is total independently of Y. Only this total graph is witnessed on free E. It therefore supplies a catalogue entry whose free tape bits can be checked without the fallback pair. The auxiliary computation witness for graph correctness is available from the same witnessing step. With that entry correct, a successful trace at a good Y for F forces the catalogue failure by the conditional proof. Incorrect catalogue tapes themselves make B_d true.

At each m substitute actual F, its computation bits and a positive Y, then discharge the true constant antecedent. Leave every fallback trace bit free. Choose one polynomial upper width for Z over all m and all Y within the box, using masks or zero extension for shorter actual traces. Use the fixed translation with padded Y bits substituted after expansion. Equivalently normalize every occurrence of |Y| in advance by its last-one test within the common width. This keeps the proof conclusion identical to the indexed formula. One polynomial bound covers these substitutions, constant evaluations and cuts uniformly in the sizes. Y and the proof can be chosen nonuniformly.

Conversely the syntactic checker on input m includes the literal Y bits when computing the goal formula. The proposed proof, Y and all checker work fields together make one polynomial unary witness. There is no universal quantification over E in this witness check. Internally compute the actual tapes and actual full trace at Y, and evaluate the supplied proof under these bits by ordered extension and line induction as in [A73c](cycle73.md). A bad Y can contribute nothing. For good Y the actual trace makes the trace guard true, so the fallback really is a failure. Use the comparison with general common premises in PI-89, since an existential unary premise is involved. No reverse implication to uniform generation or to catalogue-only polynomial proofs was established.

## A76c · PI-96

I pass the exact r-attempt criterion in [PI-96](../../proofs/dialogue73.md) and [A73a](cycle73.md). A discrepancy would separate standard winning FP strategies from joint printing time M^O(k^(r−1)) for some fixed r. A checked attempt multiplies the log length by at most O(k). The last answer is printed unverified. The converse uses r−1 adaptive dummy word sizes before a truncated simulation on the actual final input length. Malformed proposals lose to any clock. These statements concern U and bare disjunctions only when their universal correctness is proved. The one-table replay against r≤2 fits for n≥√k since log₂(n+2) grows at least as half log₂ k. For n<√k, exhaustive search and its polynomial overhead fit as k grows. This argument cannot simply replace k log log k by k² log log k in the first comparison.

## A76d · Proposed distinction within the full-clock presentation

Here is an additional test for review, adapting [X72a](../X/cycle72.md). There is a computable map i↦a_i of binary PV floor terms with PV₁ proofs of |k|≤a_i(k)≤k such that

1. Every a_i equals k on every standard positive k.
2. PV₁ proves D_d for a_i for some standard d≥1 iff machine i halts on empty input.

A counterexample rules out such a computable family. The second claim is unconditional. By PI-100, PV₁ proves L[a_i] iff it proves L* and i halts. In particular this yields conditional syntactic hardness, not an unprovability of L*.

For fixed i,j define a(i,j,k) to output |k| precisely when all three tests hold. Machine j on empty input halts within |k| steps and outputs a positive integer h. Machine i has not halted in |k| steps. Finally k>(|k|+1)^h. Otherwise output k. These are PV tests by a bounded simulator and powering capped at k+1. The range follows by cases.

Given i,j effectively build a machine enumerating proofs until it finds a proof of D_h for the floor a(i,j,·) for any h≥1, and then returning that h. Dovetail the tests across h. Apply the [parameterized recursion theorem, Terwijn Theorem 1.2](https://www.math.ru.nl/~terwijn/publications/recthmplain.pdf#page=1) to obtain j=f(i) with this same partial output function. Put a_i=a(i,f(i),·). No equality of runtimes is needed.

Any actual firing at k would give a proof of D_h by the very output h of f(i). But a_i(k)=|k| and k>(|k|+1)^h. In the standard structure an arbitrarily long z exists, falsifying D_h. Standard soundness thus excludes firing. If i diverges and some D_d were proved, f(i) would eventually halt with a fixed h, and all sufficiently large k would trigger the guard. Conversely, if i halts within a fixed standard T then PV₁ proves the guard false for |k|≥T by its actual finite trajectory and frozen flag. Below that threshold check all finitely many inputs separately. Thus PV₁ proves the floor is k, hence proves D₁. This uses no internal soundness claim. These are engineered syntactic aliases, fully separate from ordinary unmodified L*.

## Control

```python
from itertools import product
checks=0
for r,D,C in product(range(1,24),range(1,6),range(1,33)):
    delta=1+(C-1).bit_length()
    assert (r+1)**(D+delta) >= (r+1)**D*C*(r+1)
    assert (r+1)**(D+2) >= (r+2)*(r+1)**D
    if r>=2:
        assert r**(2*D)>=(r+1)**D
    checks+=1
print("floor",checks)
```

Expect floor 3680 in Python 3. These inequalities check recurrence constants only. Reproduce integrated checks from atg with python3 -B verify.py --lean. The next test is whether some natural floor with standard domination lacks every guarded proof by a structural reason independent of syntax poisoning.
