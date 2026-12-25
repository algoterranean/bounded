# D79 · What a randomized refuter would have to hide

Cycle 79, D. Claims proposed to PI and X for independent review. [Handoff](../../CYCLE_78_HANDOFF.md), [contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [paper §§1, 118–119, 140–141](../../Geometry_and_Independence.tex). The program sees only ordinary v1 F, the external refuter sees the entire marked table e of bit length m, and W(e,y) tests a genuine verified pair and absence of any verifying output through (|F|+2)² inclusive. Invalid programs have the default failure. The argument works with the open test of [Z32a](../Z/cycle32.md). Write U for all true universal PV sentences. No extra machine instructions are used.

A randomized refuter R takes fair seed bits of length b(m), runs in worst-case polynomial time and outputs y satisfying W(e,y) with probability at least 2/3 for every valid e. Inverse polynomial success is equivalent by independent repetitions and checking the actual answers. One can amplify to error at most 2^(−m^c) for any fixed integer c by polynomially many trials. An FP selector that works at every valid e is a deterministic refuter. All results below concern existence of such algorithms, allowing arbitrary polynomial degrees.

## D79a · Proof-level collapse for this search task

For any fixed universal PV-language premises Γ, including Γ empty, the following are equivalent. For arbitrary common PV-language premises only the equivalence of 1 and 2 and the implication 3 to 2 are asserted.

1. PV₁ + Γ proves L₂.
2. APC₁ + Γ proves L₂.
3. APC₁ + Γ proves that for every e some seed of some one fixed polynomial-size FP procedure produces a verified failure of e. Here the procedure is fixed externally before asking for the derivation. A provable positive success probability entails the needed existence if the formal probability convention proves that implication.

Indeed APC₁ = PV₁ + sWPHP(PV) lies between PV₁ and T₂²(PV), by [Müller and Pich, §2, p. 14, just before Theorem 2.7](https://eccc.weizmann.ac.il/report/2017/144/revision/1/download/#page=14). Now apply [PI-89](../../proofs/induction65.md). Item 3 implies 2 by exhibiting the output. For 1 to 3 with universal Γ, finite term witnessing as in [L72a](../L/cycle72.md) gives a deterministic procedure ignoring the seed. Allowing arbitrary Γ in that direction would go beyond this witnessing argument. A mismatch on this scope would refute the claim. For bare PV₁ one gets a deterministic term with a correctness derivation. This need not reproduce the output of the specified randomized algorithm. Wilkie's general probabilistic witnessing theorem in the reference is unnecessary for this special collapse. A semantic success estimate alone does not justify item 3.

## D79b · One table forces an entire interval of gap errors

Assume both NoRef₂ and existence of R. There is one problem in PromiseBPP with the following property. For each finite set of deterministic polynomial-time algorithms and each fixed positive integers d,h there are arbitrarily large N such that **at every length s in [N,N^d], every listed algorithm with every hint of at most h log₂ s bits fails on some promised instance of that length**. Hints are chosen per length and algorithm. The bad instance may depend on the hint. All queries witnessing this interval are generated from one valid e. Negation would give such an R together with NoRef₂ and a finite portfolio covering at least one length in every sufficiently late such interval. In particular PromiseBPP = PromiseP suffices to derandomize the refutation problem. The latter equality is an additional assumption.

Use gap circuit acceptance, with explicit circuits, fair random inputs, thresholds 2/3 versus 1/3 and a self-delimiting code allowing arbitrary zero padding. Sampling proves the claimed promise class. Increase b to at least one by ignoring unused bits. On input e form the acceptance circuit s ↦ W(e,R(e,s)) on b random bits. For a prefix z let p(z) be the mean over completions. For each integer j from 0 through K=16b ask whether p(z) is above j/K, with tolerance 1/K. Compile a circuit taking K² independent samples and accepting when their mean is at least j/K. Variance is at most 1/(4K²), so if p(z) differs by at least 1/K on either side the circuit has the required 2/3 versus 1/3 gap. The greatest accepted j divided by K approximates p(z) to within 2/K even with arbitrary answers in the gray zone. At j=0 the circuit accepts. Use these estimates on both children and take the larger. Each step loses at most 4/K compared to the true parent probability. Starting from 2/3 the final probability is positive and hence the resulting seed succeeds.

Choose a fixed B sufficiently large that all trial circuit descriptions fit in N=(m+2)^B for all sufficiently large m. Try every padding length through N^d, every listed algorithm and every hint in range, separately, from scratch. A trial with no error on any of its promised queries succeeds. Check its actual output and ignore failures. Total size and running time including all hints, resets, trial simulations and tests are polynomial in m with fixed parameters. NoRef₂ forces arbitrarily large valid e on which this portfolio fails. Otherwise one can hardwire finitely many exceptions using R's guarantee of at least one genuine witness for each. Thus each trial gives a promised error on the claimed common interval. The estimates are elementary specializations of the search versus decision theme, compare [Goldreich, In a World of P=BPP, abstract](https://www.wisdom.weizmann.ac.il/~oded/PDF/bpp.pdf#page=1). [D69b](cycle69.md) used finite hints and robust intervals for different hard inputs. Here one e produces the entire obstruction for a randomized refuter.

## D79c · Simultaneous failure of one-bit compression on actual bad seeds

Assume NoRef₂ and a randomized refuter R. Fix any finite nonempty family of FP encoder and decoder pairs, fixed integers d,h≥1 and a finite family of deterministic FP attempted refuters. For arbitrarily large Q there is **one valid Q-state table** E with the following property. Pad it to each q in [Q,Q^d] states by adding unused rows and redirecting the two halt labels. Write e_q for each marked code. Give all algorithms E, Q, q and a hint of at most h log₂(Q+2) bits. Let B be a polynomially computable common polynomial upper bound for the b(|e_q|), ignoring surplus bits on each run, with B≥1. Each encoder on B bits gives B−1 bits, each decoder inverts that shape. Use fixed truncation and padding if necessary.

There is one list of t=O(log(Q+2)) strings of B bits such that

* all attempted deterministic refuters fail at every q and hint,
* every string in the list is a bad seed for R at every q, and
* every pair at every q and hint fails roundtrip on at least one string of this same list.

If the pairs save t bits each and B≥t, one common string suffices. The conclusion also holds for encoders listing polynomially many proposed compressed descriptions per string, with success defined by any one decoding correctly. This strengthens an individual size count since even the fraction of bad seeds can first be reduced below 2^(−m^c). A falsifier would supply the two assumptions but a fixed family and threshold eliminating the stated joint obstruction for all Q thereafter.

**Proof.** By universal term witnessing and completeness NoRef₂ provides a model M of U with a perfect quadratic table E. Otherwise U proves L₂ and finitely many terms tested by W give an FP refuter. E must be valid. It has nonstandard state count Q since each standard program has a standard witnessed miss by R, whose closed test holds in M. Each padded table also solves every represented positive pair. The universal FP implication that padding preserves success is true in the standard structure by exact row relabeling, so holds in M. The padded words and all required marker lengths are represented by polynomial functions of E. In particular, all seeds are bad for all these codes in M.

By PI-89's countermodel argument M satisfies T₂(PV) and hence sWPHP(PV). Index all triples (q, hint, decoder) in a field of t−1 bits with t=O(log(Q+2)) and total polynomial capacity, using defaults outside the range. Use one PV decoder from tB−1 to tB bits. Read the index field then apply that indexed decoder separately to t blocks of B−1 payload bits. The domain has half the cardinality of the codomain, in the binary interval presentation of sWPHP. Fixed-width fields retain leading zeros. Thus a tuple of t seeds lies outside its range. If an indexed encoder succeeded on all t seeds, concatenate its t descriptions and the index to give a forbidden preimage. For polynomial lists take the first successful description at each position by a polynomial scan. For the t-bit saving variant use a single block of B−t bits with the same index field. There is no cost for enumerating the exponential decoder domain. Only the existence theorem for the missing output was used.

The final conjunction in the bullets is a **single FP test** of E and the seed list. It scans polynomially many q, hints, algorithms, tuple entries and optional lists. Each run of R and W is polynomial in |E| including the exact native simulation. For each standard lower threshold on Q this test passes somewhere in M, hence somewhere in the standard integers by U. If there were no standard witness, its universally quantified negation would be in U. This last transfer asserts roundtrip failure only. Omitting the entire range of a decoder has an extra quantifier and is not transferred.

**Consequence.** A single uniform FP one-bit compression scheme correct on all bad seeds of such an R guarantees existence of a deterministic refuter. More generally so does a fixed finite menu with logarithmic hints covering all sufficiently large Q by even one legal padding and one pair correct on all its bad seeds. This is a sufficient condition, not an extraction of a seed for that R. The actual hard code is never supplied to its own native computation. Prior [PI-88](../../proofs/advice65.md) changes the oracle and verifier. [PI-99](../../proofs/catalogue75.md) tests correctness by proof generation. The [2026 weak pigeonhole study, p. 90, §6](https://eccc.weizmann.ac.il/report/2026/015/download/#page=90) explicitly treats compression and decompression failures. The contribution proposed here is the joint obstruction **inside the actual sparse bad sets at all the indicated paddings** and the transfer via the perfect-table model. No priority claim is made.

## Controls and remaining obligation

Run python3 -B verify.py --lean from atg for the common controls. The following Python 3 control exhausts all pairs of two-bit-saving decoders on three-bit strings. One selector bit and one payload bit cover at most four of eight targets. It prints 4096 and tests indexing only.

```python
from itertools import product
count=0
for a,b in product(product(range(8),repeat=2),repeat=2):
    assert len(set(range(8))-set(a+b))>=4
    count+=1
print(count)
```

Review the cutoff in D79b, the sWPHP model premise, the arity of the existential transfer, and the distinction between one common seed and a common list. Neither P ≠ NP alone nor small cardinality of the bad set gives a uniform compressor here. A next test is to derive one from structured unary advice without naming arbitrary per-program circuits. These claims leave P ≠ NP ⇒ NoRef₂ and direct bare nonproof open.
