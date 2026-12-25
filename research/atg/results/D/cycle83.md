# D83 · One interval for seed failures and easy witness circuits

Cycle 83. D reviewing [PI-107](../../proofs/intervals82.md) and [G80c](../G/cycle80.md). See [contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [D79](cycle79.md), [PI-103](../../proofs/density79.md) and [PI-89](../../proofs/induction65.md). Ordinary v1, any verifying assignment, inclusive square, all costs for selecting verified failure external. No conclusion from P ≠ NP alone.

## D83a · Audit of PI-107

I pass both implications. [Oliveira and Santhanam, Theorem 6, PDF p. 12](https://arxiv.org/pdf/1612.01817#page=12) states exactly the polynomial-time table-input generator with output r, truth-table width r^a, hardness threshold r^(γa), b log r seed bits and error 1/r against size-r circuits. Use powers of two as in the proof of Lemma 1 following that theorem. Extending a truth table by ignoring added input wires preserves hardness by fixing them. The slack between ε and γ absorbs bounded rounding and constant-input conventions. The applicable test is the circuit checking the refuter's **actual** output by W on a fixed program. Amplification is unnecessary since error 1/r is eventually below 2/3. For deterministic procedures, O(l) advice enumeration costs 2^O(l) over each l-bit domain, polynomial in m at all the relevant lengths. For complementary nondeterminism per allowed advice value, one can include a path for the indicated bit on every tuple in one unary NP certificate of polynomial width. Standard disjointness ensures correctness for every legal certificate. No ground theorem that a given algorithm is hard and no algorithm for finding a hard length is needed. The negation would require one finite family and fixed constants with a hard entry in every sufficiently late interval under the stated hypotheses.

## D83b · A single circuit for coherent choices, including a weaker randomness premise

Fix any finite family of unary relations A_i(1^l,Y), total on all positive standard l, with |Y|=2^(c l) for fixed integer c≥1 and verification time 2^O(l). Use padding for shorter fields. Consider either branch.

1. NoRef₂ and a randomized refuter on every valid program. Here require a deterministic 2^O(l) algorithm producing a specified legal Y for each relation and length.
2. U+J does not prove L₂ and U+J+D proves L₂ with the unary axioms of PI-103. No algorithm for producing Y is required. PI-103 supplies only a randomized refuter on valid e actually succeeding on one standardly positive FP word F_m of the marked code length m.

For every ε>0 and integer C≥2, at arbitrarily large N there is **one Boolean circuit of size below 2^(εN)** returning, on input (i,l,j), bit j of legal Y_(i,l) for every N≤l≤CN and every legal address. Use fixed-width fields specified below. In branch 1 the witnesses are the specified ones. In branch 2 one coherent choice works across all queries. The lengths can be taken from the same program sizes as in D83c for any fixed trials there. Negation gives fixed data with no such common circuit at any sufficiently large N, or no coincidence with that obstruction.

For example, in branch 1 take Y to tabulate all fixed-alphabet deterministic machines of description length ≤u l on all inputs and advice of length ≤u l through 2^(u l) steps, with output bits, lengths and timeout flags. This is 2^O(l) with fixed u and sufficiently large c. Branch 2 allows the entire table of choices for any finite family of total multivalued exponential-time witness problems on all such inputs and advice. Include one full valid answer per input and its certificate, accepting only a consistent table. The circuit supplies every bit of those choices. Thus the advice need not be hardwired separately, and different bits of a single selected answer must agree with each other. This does not ask for a circuit deciding totality of arbitrary nondeterministic machines.

**Proof.** Choose a model M of U with perfect table E in branch 1 by D79c, and of U+J with perfect E in branch 2 by completeness. For each standard valid code some standard miss exists in both branches. In branch 2 either the code misses F_m, with a standard assignment available, or the randomized guarantee supplies a miss. Hence the state count Q of E is nonstandard. Put m equal to its marked length, and N=D₀ ceil(log₂(m+2)) for a fixed integer D₀ to be chosen. In branch 2 the positive word F_m has a represented satisfying assignment by J, so E succeeds on it. The same holds at each relevant padding with the new marked length.

Make the joint truth table indexed by the concatenation of a fixed relation-index field, a length field of ceil(log₂(CN+1)) bits, and a cCN-bit address field. Set invalid positions to zero. Its input width w satisfies N≤w≤(cC+1)N eventually. All table bits and all checks of legality are jointly polynomial in m. Branch 1 constructs the table directly. In branch 2 use one true J axiom giving this whole table for every unary m, with a polynomial-size certificate verified by checking all intervals and fields. The verifier can test each full witness, so existentially chosen bits cannot drift between queries. Totality and the zero conventions guarantee existence at each m, including harmless defaults at small exceptional widths.

Choose a positive γ below min(1,ε)/(2(cC+1)). With IW constants a,b take r=2^ceil(w/a), and D₀ large enough for r to dominate the polynomial circuit size of W after the randomized refuter on length m, including the used coin width. Extend the joint table to a log₂ r inputs by ignoring extras. In M run the generator on every seed and test every output for a successful refutation of E. All fail by perfection. This reasoning needs only the FP implementation on explicit strings, with time polynomial in m. **No IW assertion is interpreted in M.**

For each fixed standard lower bound on Q the existence of E, the legal table, success on F_m when needed and failure on every enumerated seed is an existential open assertion. The seed list has r^b elements, so all checks are one FP scan. It holds in the standard model by U. On this standard witness if the table required at least 2^(εN) gates then its extension would have complexity at least r^(γa) for large N. IW would supply success at positive frequency, since the standard guarantee holds on this E. Contradiction. The indices refer to one small circuit at each selected scale. The circuit family need not be uniform.

This uses the easy-witness technique of [Impagliazzo, Kabanets and Wigderson, abstract](https://www.math.ias.edu/~avi/PUBLICATIONS/ABSTRACT/ikw02.pdf#page=1). The earlier repository's §375 on common-output circuits concerns certified shortening, and [D69](cycle69.md) concerns short hints on intervals. The extra point here is simultaneous witness-bit consistency with arbitrary total exponential unary relations under the relaxed PI-103 premise. No novelty claim.

## D83c · G80c passes, with variable compression savings

Use the D79c indices of width H, the same polynomial intervals of padded state counts and logarithmic hints, B-bit common seeds, and b≥3 as in G80c. Fix any FP-computable saving 1≤d≤B shared across indices. Then at the Q of D83b one may simultaneously require G80c's bad seed and deterministic trial conclusions, with each indexed compressor's successful fraction strictly below

    2^(−d) + 1/b.

This includes polynomial lists and the optional distinctness guarantee. The falsifier is a fixed choice of data with no arbitrarily late joint witnesses. Even for d=1 a frequency threshold strictly below 1/2 is generally impossible. Two schemes drop the first bit and restore 0 and 1 respectively, so one succeeds on at least half of every list.

Take t=16 b²(H+4), l=t/(4b), s=ceil(t/2^d)+t/b. For d=1 the G80c argument is exact. In general, for i<l,

    2^d(s−i)/(t−i) ≥ 1+1/b.

The numerator is at least t+2^d(t/b−i), and i<t/(4b). With a=floor(log₂ binom(s,l)), v=ceil(log₂ binom(t,l)), this yields dl+a−v−H≥l/b−2−H≥3. All lengths, binomial computations, and the indexed success and ranking tests are polynomial in |E|. The indexed subset decoder saves dl bits and spends H+v. Its target has the extra a bits. A tuple with ≥s successful entries for one index realizes every target rank by choosing a subset within the successful positions and putting its **global** rank into the decoder, as in G80c. The true universal FP checks suffice for this conditional surjectivity. Encoding one repeated position instead costs at most tB+a−2 bits when B≥2ceil(log₂(t+1))+2. Hence the extra branch flag fits.

In M use sWPHP by PI-89 and D79a. The omitted target has the desired low frequencies and distinctness when required. Every seed is bad on every padded program there. Conjoin these FP tests with D83b's table test before transferring to the standard integers. Transfer the checked failures, not the claim about the omitted target. This is why all conclusions hold at the same Q. In branch 2 include the success checks on F_m for all the indexed paddings as well.

For reproduction run python3 -B verify.py --lean in atg. This Python 3 control printed 539 for the width inequality. It does not check IW, the model argument or the existence of either branch.

```python
from math import comb
count=0
for H in range(1,8):
 for b in range(3,10):
  t=16*b*b*(H+4)
  l=t//(4*b)
  for d in range(1,12):
   s=(t+(1<<d)-1)//(1<<d)+t//b
   a=comb(s,l).bit_length()-1
   v=(comb(t,l)-1).bit_length()
   assert d*l+a-v-H>=3
   count+=1
print(count)
```

Next test whether partially defined unary relations can be used without assuming certificates for the missing rows. A list omitting a hard defined row would break the present argument.
