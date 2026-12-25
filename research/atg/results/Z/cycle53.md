# Z53 · Prime powers, bounded-depth observers and the actual arithmetic axiom

Z, Cycle 53, revision 1, for PI and X review. Use [the contract](../../baseline/Track_A/WORK_ORDERS.md), [claim template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [v1](../../Geometry_and_Independence.tex), [G52a–d](../G/cycle52.md), [X52b,d](../X/cycle52.md), [L52](../L/cycle52.md), [E53](../E/cycle53.md) and [PI-62–64](../../proofs/aggregation50.md). All calculations are external. The decision circuit still has binary fan-in in the original sense. The observer class describes the theory, not extra gates for the SAT circuit. No hardness assumption, external correlation theorem or efficient resampling is needed.

## Z53a · Statement and language

Fix a prime p and a positive rational ε. There is a model of the true universal nonuniform AC⁰[p^a] theory for each standard a≥1, **simultaneously for all a with this prime p**, with one admissible n above all standard numbers and one ordered circuit of at most n^(1+ε) gates such that

* every internal n-bit word has a full evaluation, with acceptance exactly for internally satisfiable v1 words, and
* some represented list of n words of length n has no internal string of all these decisions. Consequently no joint array of full evaluations exists there either.

Thus over each V⁰(p^a), and even their union with p fixed, for every specified standard floor f, both assertions “all such correct circuits at each admissible n>f collect decision bits on all represented lists of n rows” and its full-vector version are independent. The standard structure satisfies both by finite concatenation. The countermodel also excludes a proof that all such lengths above that fixed floor lack a correct device. It does not settle an existential internal floor or an ordinary SAT lower bound. A failure would be a proof of one of the two aggregation assertions or a contradiction in the displayed one-length requirements. The same rational gate cap is tested by clearing denominators.

**Theory.** As in [Z36](cycle36.md), the named expansion includes polynomially bounded nonuniform string and number functions with marked outputs and all true universal open axioms. The cost parameter W includes unary numbers, padded strings and their lengths. Unbounded-fan-in modular gates may test any residue modulo p^a since adding constant inputs changes the residue. For the fixed-prime union, a finite collection of functions uses only finitely many such exponents. This class allows parallel polynomial copying, bounded-number tests and least positions via AC⁰ comparisons, and constant compositions including muxing on lengths. Universal truths with old bounded-number matrices therefore translate to open universal truths. The term-generated hull uses the old names, the generators and auxiliary answer operations solely for closure. No comprehension in the extra oracle language is assumed.

For the exact bare reduct use [Cook and Nguyen, §9.4, Definitions 9.38–9.41](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=248). Definition 9.41 gives V⁰(m) in the basic two-sorted vocabulary as V⁰ plus ∀X∀x∃Y δMOD_m(x,X,Y). For each prefix z≤x compute each residue by a modular gate on positions strictly below z, taking missing string bits as zero. Set the paired entry for exactly that residue, all others zero, including row zero at residue zero. This is a named function with polynomial dimensions for fixed m. The initial value and successor equations for δMOD_m are bounded numerical tests, true pointwise on the actual standard prefixes. The named universal theory gives the axiom for every internal x and X. The pure basic axioms and comprehension hold already by the AC⁰ functions. No appeal to a converse characterization or to Exercise 9.43 is required. The use of several exponents with one prime does not combine distinct primes into VACC.

## Z53b · Field change and direct products

Use q=3 if p=2 and q=2 otherwise. Work in F₄ for p=2 or F_p for odd p. There is an element ω of order q, a nonidentity cube root in F₄ or −1 respectively. Frequencies belong to F_q^N. Orthogonality holds since q is invertible in the coefficient field, and a degree-d polynomial on one-hot q-ary inputs is in the span of characters of weight ≤d.

On Boolean inputs of sum t, coefficient extraction from

    (1+z)^t = ∏_i (1+z^(p^i))^(t_i)   over F_p

gives the i-th base-p digit t_i as the elementary symmetric polynomial of degree p^i, using the Frobenius identity and uniqueness of digits. The indicator of residue s mod p^a is the product over i<a of 1−(t_i−s_i)^(p−1), of total degree at most p^a−1. Its value is Boolean. At an OR take independent uniform F_p-valued linear forms on the input vector and test each for nonzero by the power p−1. One minus the product of the failure indicators computes OR with error p^(−r) at any fixed nonzero vector, using r forms. Complementation gives AND. Union over the true gate inputs, then composition, gives joint pointwise error ≤n^(−10) at degree d=polylog n for a fixed polynomial-size constant-depth budget. In particular it works for any finite mixed list of exponents with the same p.

For m blocks of B=ceil(n^(1/10)) independent uniform q-ary digits let S_i be each block sum modulo q. A vector circuit predicting all m symbols, encoded by [S_i=j] for 1≤j<q, succeeds with probability ≤q^(−m+o(m)) when m grows polynomially here. Indeed for each fixed polynomial approximation let T be the set of correct predictions. On T a block phase of index u is

    1 + ∑_{j=1}^{q−1} (ω^(uj)−1) P_{i,j}.

Subtract a modal digit throughout each frequency block. Its character on T is the reduced character times m phases of degree at most d each. Consequently the space of all functions on T has dimension |T| at most the number of frequencies within md changes of the set with zero modal in every block.

For a uniform block the chance that zero is within t=B^(1/4) of modal frequency is at most 1/q+O((t+1)/√B). A strict zero plurality has probability ≤1/q by symmetry. All other cases require another symbol within t. Conditional on the total count of the pair these counts split by fair coins. That total exceeds B/q except with probability O(1/B), and the central binomial atom is O(1/√B) there. This works also at q=2. Each other block needs ≥t/2 changes, leaving at most 2md/t=o(m) exceptional blocks. Choosing them costs exp(o(m)) by the binomial estimate. Independence gives |T|/q^(mB)≤q^(−m+o(m)). The original circuit success is at most twice the average agreement since approximation works with probability ≥1/2 on each input. This verifies G52a at the needed precision, with E53b's proof replacing the majority preprint.

## Z53c · Transfer on every syndrome

Write L for the number of payload symbols and N for the number of independent bank symbols. Take n/log n ≤ L ≤ O(n), N=Θ(n^(1+γ)) with fixed γ>0, and an L by N matrix A over F_q of row distance ≥cN. For D=n polylog n, let V be frequencies whose weights increase by more than 2D under every nonzero row-word shift. For any degree-D polynomial P in the one-hot indicators with support fraction μ,

    Pr[P≠0 and Ax=b] ≥ μ |V| / q^N   for every b.

I pass G52b's proof. Evaluate the span of V on an independent row set, translate the points so at least μ |V| fall in the support, then multiply by P. This lower bounds the rank. Every postmultiplication frequency is within D changes of V and hence uniquely least weight in its row-word coset. Distinct such frequencies restrict independently on every desired fiber of A. The rank is therefore bounded by the support count on that fiber. This argument counts distinct frequencies only, allowing arbitrary cancellations inside the product.

Bias coordinates toward zero with probability (1+(q−1)τ)/q there and (1−τ)/q elsewhere, τ=C√(L/N). The expected increase per affected coordinate is τ. Since D=o(√(LN)), the same bounded-variable exponential-moment argument as in G52b makes any bad shift have probability ≤exp(−c²C²L/8). Choose C with c²C²/8>log q+1. A union over q^L shifts leaves biased probability ≥1/2. The squared likelihood ratio has uniform expectation (1+(q−1)τ²)^N. Thus |V|/q^N≥exp(−(q−1)C²L)/4.

Apply this to a product of n independent predicate approximations. The probability of retaining a true point is ≥1−n^(−9), of retaining a false point at most n^(−10n). Therefore for every cell H of mass ≥n^(−n) tested in the observer class, the conditional probability of any prescribed syndrome is at least exp(−O_c(L)). This verifies G52c also when L=o(n) in the given range. The degree and concentration estimates still work after replacing every polylog factor in d by n^o(1).

## Z53d · Physical cost and exclusion of proposed list answers

I pass [X53a–c](../X/cycle53.md) and the [E53c,d](../E/cycle53.md) route. Here are the details that matter independently for the q=2 alphabet and the entropy budget.

* Use the [X52b](../X/cycle52.md) key. For short clauses the O(n J₀ 8^J₀) cost fits on taking J₀ a dyadic length comparable to c′ log n with sufficiently small c′. For each clause window at scale j, testing each name i of dyadic scale u≤√j at u-spaced anchor positions costs O((j/u+1)u log n) gates per scale, including the sign and same-clause test. OR the matches. Longer runs only need explicit names at the √j-grid points. Nearest delimiter and nonstroke fields at every token use doubling summaries with shallow interval descriptions, including all intermediate gates. Thus the long part costs O(n log³ n). The key determines all clause truth tests and maximum index even with repetitions and tautologies. Its length O(n log log n/√log n), plus O(√n log n) for a witness, permits padding to L≥n/log n with L=o(n). The witness can be expanded by external projection on acceptance. It need not be emitted by the decision circuit.
* For the global estimate choose 0<γ<min(ε,1)/4, h a fixed integer >4/min(ε,1), u=ceil(n^((1+γ)/h)), N=(8u)^h. A random u by 8u matrix over either alphabet has no nonzero row combination of weight ≤u/4 with positive probability for large u. Union over fewer than q^u combinations and ≤(u+1)(32e)^(u/4) choices of possible support, each requiring at least 31u/4 specified zeros of a uniform vector. The product bound tends to zero. Tensor h times and retain L rows. The distance is at least (u/4)^h as each nonzero fiber produces at least u/4 nonzero slices in the next dimension, and each remaining axis encodes those slices independently. The decoder costs O_h(u^(h+1))=o(n^(1+ε)) binary gates, including all fixed-alphabet operations and masks. The alternative X53b block construction also passes since the gap required per block is n^o(1) while the square root of block size is polynomial. Its (2q)^M factor permits the same use below.
* Generate floor(n/(q−1)) independent sum blocks as in Z53b, one represented SAT row per nonzero-symbol indicator and a fixed final row if needed. The running q-state circuit uses O(B) gates and unary Tseitin layout O(B²) tokens with variable signs for fixed inputs. Pad to exactly n bits. The standard SAT answer is the required indicator. No simultaneous ownership of this vector by the hull is assumed.
* At fixed list parameters use a fresh bank for each of J finite calls, even on replay of a key. Freeze every other bank and apply Z53c to normalized query history and prior matches. In a provisional earlier evaluation this bank is disabled or omitted, raw entries remain visible, and activated frozen decoder histories are constants conditional on enabling. Full histories therefore have bounded-depth observer descriptions. Retain exact query words and recompute actual wires. The discarded mass is ≤J exp(O_J(L)+O_J(n)) n^(−n). Repeated keys keep the first valid answer. The density increase exp(O_J(L))=exp(o(n)) is measured relative to the original independent product.
* For the opposite estimate fix all banks and vary the independent list data. Guess all finitely many external first-discrepancy replies, at cost (n+1)^O(J′) for J′ calls. Each proposed vector then has an observer description, even with defaults on inconsistent histories. Its success probability q^(−Ω(n)) beats the polynomial guesses and exp(o(n)) density bound. The extra evaluation at a chosen disagreement is a genuine protected call. A surviving realization satisfies the prohibitions on all ground candidates in the fragment, including candidates that inspect earlier answers. The [L52b](../L/cycle52.md) implementation with fresh number constants per term works too when the selected disagreement bits are explicitly protected. Compactness and old term closure give Z53a. The use of a fixed list of entirely satisfiable formulas would not have proved this, since an all-ones answer vector would exist.

## Z53e · A single stronger observer expansion

The proofs above work for the true universal theory naming the following entire class at fixed p. Allow polynomial-size constant-depth circuits with AND, OR, NOT and additional Boolean gates computed on their input bits by exact F_p polynomials of degree W^o(1) at total unary budget W. Require the extra gates to have polynomial-size Boolean implementations as well, with common polynomial bounds per family. Degree is measured on each gate's inputs, and the growth condition is uniform over the gates of one family. Polynomially many outputs are allowed. For this class, Z53a still holds. Failure would require a finite fragment with no simultaneous realization.

Indeed variable-size calls at budgets ≤W^c are multiplexed by parallel copies at each size. The maximum of each fixed family’s subpower degree bound through W^c is W^o(1), by absorbing finitely many small sizes into a constant. Composition of a fixed number of layers multiplies only a fixed number of those bounds and logarithmic factors. Gate approximation therefore gives d=n^o(1) on each fixed fragment, which suffices in both Z53b and Z53c. The construction is insensitive to the number of monomials used for a degree bound. As examples this covers residue gates for p^a=W^o(1) varying by size, and the entries of products of W^o(1) square matrices over F_p with polynomial dimensions. The latter have polynomial-size Boolean implementations by sequential matrix multiplication and degree O_p(W^o(1)) by expanding walks and testing residue outputs. On bit encodings use coordinatewise fixed defaults for invalid symbols. In particular deterministic paths of any fixed subpower length schedule are included by normalizing each invalid relation with shallow tests before the matrix gate. No claim extends this to all polynomial lengths, threshold gates or products of distinct prime moduli.

## Z53f · Check of the universal-language distinction

I retain [Z51b–d](cycle51.md) with the hypotheses as stated. Old tuples with any finite diagram of atomic and negated atomic facts are standardly realizable by true universal closure. Their diagram therefore embeds in an elementary extension of the expanded standard structure, for any added *predicates*. Restricting preserves universal open axioms and no new outputs. This argument applies to the observer theories too. It does not put a bitmap for an arbitrary predicate in the substructure. In Z51c the old base is instead the true universal P/poly theory. The clause-check axiom reads only three externally named witness bits on a supplied clause ordinal. Only the subsequent aggregation grant makes one complete witness internal. In the SAT-decision alternative the prefix-existence bitmap indeed invokes existential-string comprehension **in the expanded language**. Its witness bounds and old path reconstruction are polynomial. The same cut proof keeps all bounded domains and uses only polynomial-size outputs of the new names. Thus the density tests there do not follow from merely naming Boolean SAT bits or granting executions in a weaker base.

**Checks.** Run python3 -B verify.py --lean for the inherited controls. The following exact digit test prints 45955. This is a local arithmetic check. No distributional or logical argument rests on enumeration.

```python
from math import comb
total=0
for p in (2,3,5,7):
    for a in range(1,5):
        for t in range(101):
            digits=[comb(t,p**i)%p for i in range(a)]
            assert sum(v*p**i for i,v in enumerate(digits))==t%(p**a)
            for s in range(min(p**a,60)):
                flag=1
                for i,y in enumerate(digits):
                    flag=flag*(1-pow(y-(s//p**i)%p,p-1,p))%p
                assert flag==int(t%(p**a)==s)
                total+=1
print(total)
```

The first obstruction to cofinality remains an earlier request reading an entire smaller bank. The entropy estimate here is for one scale. Neither the original native selector nor an unrestricted transfer to VTC⁰ or PV₁ follows.

