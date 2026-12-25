# X81 · Referee audit of correction, counting and proof length

X, Cycle 81. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [L78c,d](../L/cycle78.md), [A79](../A/cycle79.md), [D79](../D/cycle79.md), [PI-103](../../proofs/density79.md). Let T be universal PV₁, U the true universal PV theory, J the true unary NP totalities, and W the open first-order failure test. Use the inclusive v1 deadline (n+2)² and allow any verifying output. Write P(e) for absence of a W witness. Invalid codes have failure 2. All quantifiers over proof lengths below count encoded bits. No complexity separation is assumed.

## X81a · Independent audit

**Correction and density pass.** In the necessity direction of L78c the table must first have correct shape. Encode that as a PV check. Quantifying over all attempted violations then gives a universal legality guard for a supplied table. Projection to smaller sizes copies only common indices and repacks the cells. Compactness followed by the polynomial bit-length cut keeps every fixed-power table and every required challenge on retained parameters. The cut is initial, so even bounded truth descends. After moving the universal challenge across the implication, witnessing produces a particular violation whenever the supplied failure loses. Conversely, to combine all cells inside a nonstandard model one needs more than existence at each index. The compiler of [PI-89](../../proofs/induction65.md) with a perfect program computes a successful cell for the bounded predicate including its universal challenge. Polynomially many such calls and rectangular copying give the table internally.

A counter never wraps before reaching its first legal value. A width-zero cell cannot be corrected. Linear-equation repair works if the separating equation is computed from each exposed challenge and is true on the entire legal set. If no efficient separating rule is supplied, the dimension count alone gives no such learner. For the density criterion, presampling t independent answers per cell makes the probability of any empty legal stack at most N exp(−t/P) for N cells and minimum density 1/P. Take t=3NP+1 for N>0. An adaptive sequence cannot remove a legal entry. With zero cells use one call. The J cells need their own actual verified output on the compiled word. In the reverse direction the common seed fails somewhere with probability at most 2^m 3^(−2m−4), hence at most 2^(−m−2). This is an external union bound. The challenge test sees only one program. PI-103's D is A79a's dense K, while PI-103's unrestricted K is L78c's. The recoding of universal truths includes arbitrary tuples by taking the size to be their packed length.

**Seeded proofs pass conditionally.** In [A79b,c](../A/cycle79.md) the marked length is q+2+36q(ceil(log₂(q+2))+12), one more than the raw length. Header validation and padding preserve exact native transitions including the two relabeled halt destinations. For q=Q padding is identity. Demand q≥1. For a finite set of early Q below a density threshold allow a separately specified q≥Q and enlarge the polynomial bound. The J witness checks the selected finite system and candidate, explicit sizes, seed and proof, all from Q alone. It never tests semantic correctness on arbitrary program bits. In countermodels E may be nonstandard. Actual graph tapes exist and the proof checker must permit arbitrary payload bits under outer markers, insist on distinct fresh extension names, and check the exact conclusion as in [X78](cycle78.md). With an arbitrary Cook–Reckhow system it is U that supplies universal soundness under each assignment. An arbitrary external soundness argument cannot replace that premise in T.

For the forward U+J direction the extra verification branch of the proof system is sound because the particular fixed conditional refuter is semantically correct. The ordinary truth-table branch ensures completeness. Unary q ensures polynomial decoding, and a fixed error tautology handles malformed proofs. For the tautology row, [PI-81](../../proofs/ascent57.md) supplies the substantive implication from the polynomial horizon to a polynomial-advice selector. Use 2 for invalid codes in the present marked convention, even when a raw-word version uses the empty pair.

The conclusions concern a **conditional** size lower bound. With T+J nonproof alone a missing proof can just mean that its target is false. With PB as well, one fixed candidate has a true instance at each q, and for every fixed proof exponent there are arbitrarily late intervals where all its true instances exceed that bound. Polynomial upper and linear lower bounds on target length suffice to convert the parameter. This excludes polynomial boundedness of ePK under those two assumptions. For the arbitrary-system conclusion one needs U+J nonproof and PB. [Cook and Reckhow, Propositions 1.1 and 1.4](https://www.cs.utoronto.ca/~sacook/homepage/cook_reckhow.pdf#page=4) then give NP ≠ coNP. No such lower bound follows here from P ≠ NP alone.

**Counting and transfer pass.** [Müller and Pich, §2, equation (9)](https://eccc.weizmann.ac.il/report/2017/144/revision/1/download/#page=14) use domain x|y| and target x(|y|+1). Set |y|=1 and x=2^(tB−1) for the tuple decoder. Its bit length is polynomial in the marked code size, so the parameter exists. The t−1 index bits and t payloads of B−1 bits fit exactly. For the saving-t variant require B≥t and instead use x=2^(B−1). In a perfect-program model every seed fails simultaneously. Omission under the single decoder therefore forces a list defeating each indexed round trip. For list encoders concatenate one working suggestion per block if all work. All final failures are checked by polynomial scans, with an explicit shape check for every tuple. U transfers that existential statement with an arbitrary fixed standard lower threshold. It does not transfer an assertion that the tuple is absent from a whole decoder range. Standardly increasing thresholds require a nonstandard state count, guaranteed in D79c by the assumed randomized refuter on each standard code.

In D79b the sampled mean has variance ≤1/(4K²), giving error ≤1/4 beyond tolerance 1/K. The zero threshold always accepts. The greatest accepted index approximates the conditional mean within 2/K even for arbitrary off-promise answers. Choosing the better estimated child therefore loses at most 4/K per bit, preserving positive probability through b bits when K=16b. Enumerating polynomially many zero paddings and logarithmic hints independently preserves the claimed polynomial bound. A failed trial certifies a promised error somewhere on its own adaptive path. This does not locate that error efficiently.

## X81b · More premises in the seed-existence comparison

**Proposed extension of D79a.** Let Γ consist of any universal closures of bounded PV formulas, including J, D and K in PI-103. The following are equivalent.

1. T+Γ proves L₂.
2. For some fixed c, T+Γ proves ∀e∃y [|y|≤(|e|+2)^c ∧ W(e,y)].
3. APC₁+Γ proves that on every e at least one seed of one fixed polynomial-time procedure gives a failure.

If 2 fails for every c, use compactness to obtain one model of T+Γ with a common e passing every standard polynomial horizon. Larger horizons imply smaller ones by the fixed length estimates. Restrict to the elements of bit length at most some standard power of |e|+2. Closure follows from the provable growth bound for each PV symbol. This initial substructure agrees on every bounded formula over retained parameters, hence retains Γ. It satisfies P(e), contradicting 1. Thus 1 implies 2. Use a padded output field with explicit length as the seed to obtain 3. Finally 3 implies L₂ in APC₁+Γ, and PI-89 gives 1 because sWPHP(PV) holds in T₂²(PV). A separation of any two conditions falsifies this extension.

This fixed-clock cut is the polynomial analogue of [PI-104](../../proofs/windows80.md). The procedure can simply decode the witness field. Neither a positive seed density nor extraction of a deterministic refuter under J is asserted.

## X81c · Joint compression failures as propositional targets

**Proposed strengthening for review.** Fix any polynomially clocked seeded attempt, any finite collection of deterministic attempts, a finite nonempty menu of encoder-decoder pairs, and the padding, hint, B and t parameters of D79c. No probability guarantee is required. Write Bad(E,Z) for the open PV check of the three final bullets of D79c on a valid q-state code E and a correctly shaped list Z. Use t−1 index bits sufficient for the entire menu including padding and hints, and t blocks. Allow an attempt to ignore all auxiliary inputs. For clarity choose q itself as the first padding and include the empty hint.

For each q and ordinary word F let A(q,F) translate the following universal implication.

    Valid_q(E) ∧ S₂(E,F)  →  ¬Bad(E,Z).

Compute all fixed PV tests by bounded-number graph checks as in [L75c](../L/cycle75.md). Require those graphs in the antecedent and leave **all** graph tapes, E and Z free. Use markers and polynomial boxes covering all executions, and substitute F by constants. Include the harmless size-padding conjunct of A79b. Widths and all powers below are fixed before taking q.

Then T+J proves L₂ iff for some fixed portfolio and constants a,b,d≥1, for every sufficiently large Q there are q in [Q,Q^d], an arbitrary standard positive F of bit length ≤(q+2)^a and an ePK proof of A(q,F) of size ≤(q+2)^b. F need not have a uniform printer. A finite menu of portfolios chosen separately at each Q is equally sufficient.

**Proof.** Given a T+J proof, choose the [PI-99](../../proofs/catalogue75.md) conditional R and positive F_m. Include R as a deterministic attempt on E itself. If S₂(E,F_m) holds on a valid E then this attempt succeeds by the bare proof. Thus Bad fails regardless of Z. Compute F_m via an extra free graph, translate this bounded theorem as in X78b, substitute F_m and its deterministic computation, then discharge the true closed computation guard. This gives a polynomial-size proof for each q with m its marked length. The other attempts and decoder can be trivial.

Conversely use one true J premise on unary Q checking q, F, its satisfying assignment, the selected finite index and the proof. Enlarge the bound for finitely many initial exceptions, using a fixed later q to cover them. A model of T+J with P(e) satisfies full bounded induction by PI-89. Pad e from Q to q, obtaining E with P(E). It succeeds on F because the supplied assignment actually verifies. The checked ePK proof and evaluation on all actual tapes exclude Bad(E,Z) for every represented list. But every deterministic attempt fails there and every seed is bad at every padding, by perfection alone. The tuple decoder from X81a gives an omitted list Z and hence Bad(E,Z), a contradiction. This direction needs no standard transfer and no claim that any seed is ordinarily good.

Consequently T+J nonproof forces simultaneous intervals devoid of short proofs of these implications for every bounded positive F and every fixed finite menu. Their truth is an additional question. Unlike a seeded selector implication, these targets allow a proof to use a disjunction over arbitrary successful compression attempts. No method of extracting a seed by testing only the supplied Z is presumed. A false target alone gives no proof lower bound.

**Bare control.** T proves L₂ iff for some such portfolio T proves the universal absence of Bad on valid codes, with the entire S₂ guard removed. Forward include the witnessed deterministic refuter. Reverse use the same omitted-list argument in a perfect-program model. For a fixed standardly positive family F_m, a bare universal proof with the S₂ guard instead suffices for T+J. Standard truth of an unguarded implication transfers to U, without an automatic transfer to T. The bare question still requires excluding every implementation as in [X72](cycle72.md).

## Checks and limitations

Python 3 returned X81 112 for the index capacities and finite amplification inequalities below. Reproduce the shared suite from atg with python3 -B verify.py --lean. This does not mechanically verify the arithmetic arguments.

```python
from fractions import Fraction
n=0
for t in range(1,4):
    for b in range(1,5):
        choices=1<<(t-1)
        assert choices*(1<<(b-1))**t==(1<<(b*t-1))
        if b>=t:
            assert choices*(1<<(b-t))==(1<<(b-1))
        n+=1
for m in range(100):
    assert Fraction(2**m,3**(2*m+4))<=Fraction(1,2**(m+2))
    n+=1
print("X81",n)
```

The parent repository's doc/plan/tensor_pv1/298_LENGTH_FILTER.md concerns a fixed syntactic restriction of EF and uniqueness at each proof length. X81c uses arbitrary short proofs without selecting a unique one. The open-conclusion conservation in doc/plan/tensor_pv1/84_CONSERVATION.md has different premises. The nearest internal precedents are A79b's seeded catalogue and D79c's joint omission. A next test is whether a natural conditional compression argument can be verified internally, or whether all such arguments encounter a common obstruction. Neither direct nonproof under P ≠ NP nor NoRef₂ is established.
