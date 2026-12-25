# Z199 · A verified selector with no width buckets on equivalent programs

Cycle 199, Z for L and PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [Z32a](cycle32.md) universal T=PV₁. Keep full marked v1, all positive inputs, any satisfying output, final inclusive update and both work tapes. No priority assertion.

## Z199a · Independent audit of [L197](../L/cycle197.md)

I pass L197a,b. A different normalization count, terminal verdict or need for a proof of the candidate's correctness would refute the audit.

The unary state header fixes every destination width. There are q+2 possible destinations and exactly six independent legal ternary choices per row. For r syntactically accessible vertices, their ordered names other than the start give q−1 descending through q−r+1 choices. Their rows have no destinations among the unused live labels. Every unused row is completely free, even one pointing into the accessible set. Discovery in scan order recovers the injection despite duplicate rows, since every new vertex is first named at a definite scan. At q=r=1 there is one code in the class. Ordered injection and free digits give exactly the claimed mixed radix. The upper bound on digit count times bit width is polynomial in the full marked input. Compare [X114c](../X/cycle114.md)'s assigned paths for a partial layout. Here all accessible rows are fixed. A chain using the first row for successive discovery realizes the minimum, with 36q destination fields explaining the limiting factor 1/36.

Queue membership, processed prefixes, arithmetic reconstruction and equality of runs up to corresponding live labels are all checked on polynomial arrays by length induction in S¹₂(PV). The end assertions on supplied values are universal open, so [PI-89](../../proofs/induction65.md)'s conservation applies. In L197b the conditional equality follows from the W test on the expanded code, independently of how A chose its pair. Under T ⊢ L₂ a verified fallback handles every failed test. A polynomial transcript uses this substitution on explicit labels only. A standardly correct A need never use fallback on standard inputs, without any corresponding theorem of T. This agrees with the warning of [Z87c](cycle87.md) on preserving a candidate.

## Z199b · Least actual errors and one-sided change

Conditional theorem. Suppose T ⊢ L₂. For every fixed positive integer a there is **one** T-verified first selector S, and a T-verified PV converter taking any valid e of marked length m and **any** supplied witnessed miss y earlier than S(e) to m^a distinct genuine e misses. Order pairs by increasing raw formula length, then lexicographic formula and answer. Invalid codes use the standard fallback. The batch horizon is polynomial in m alone. The verified converter may also read y. A failure of the conversion on any legal earlier pair, including the empty conjunction, falsifies the assertion.

Take the verified selector R from witnessing and use its pair as an initial incumbent. Set h=m^a and use [L141b](../L/cycle141.md)'s prefix search with **no lower cutoff**, upper cutoff the actual formula length of R(e), on a padded injective encoding with the length field first. When the next incumbent bit is one, ask for an earlier key extending the frozen prefix followed by zero. Compile the open search including the entire e and its clocked verification. Use h labelled versions, with a nonempty gate encoding and tautological last tags. Accept any verifying output and decode. On success replace the incumbent. Otherwise retain it and mark the skipped prefix. Freeze the next bit. Every previous bit is unchanged.

An earlier witnessed pair fits the original bound by the order. Its first difference from the final key occurs at a skipped zero branch, since an incumbent replacement would have frozen a zero. The pair supplies a valuation on all h failed versions by [PI-118](../../proofs/unknown95.md). Distinct labels give distinct raw missed words. The empty input is a legal key and needs no special search case. All h runs, gate encodings and stored keys cost polynomial work per bit by the fixed bound on R. Trace comparisons include halt emission and frozen tail at Q. There is no recursive change of exponent or native overhead. The prefix invariants on these arrays give the universal open conversion by the same length induction and conservation as L141b.

For every e,f of arbitrary marked lengths m,M and unary k≤min(m,M)^a, there is consequently a verified procedure returning one of

* k distinct misses of **e**,
* exactly the same pair S(e)=S(f),
* a witnessed difference of native success on a positive word.

More precisely, S(f)<S(e) yields the batch or an old e success lost on **S(f)**. If S(e)<S(f), obtain the batch, an e success lost on an auxiliary word, or f solving **S(e)**. Indeed check the smaller pair against the other table. If it is missed there too, use the preceding conversion on that table. For a batch on f run e on the first k witnesses and either transfer all of them or exhibit a lost success. The common horizon is polynomial in m+M, independent of any width ratio. In particular if f preserves all e successes and misses S(e), the only possibilities are equality and a batch. If it repairs S(e) while preserving all successes, the new reply is strictly later and is itself another e miss, or the procedure returns a batch.

In any T-model omitting Batch at e,k, S(e) is the absolute least miss if k≤m^a. All programs preserving exactly e's successes and having marked length M with k≤M^a give the **same** reply, even across arbitrarily large internal padding. For equivalent f this follows by the same converter, with no need to represent a whole family. More strongly one may allow any improvement preserving all successes except that the first error must remain missed. This removes [L141d](../L/cycle141.md)'s two-bucket ambiguity, polynomial width-ratio restriction and additive size gap in this comparison. L141c,d tolerate arbitrary disagreements below a growing cutoff. That different conclusion still requires their argument. The proof here cannot demand a long reply, a distinction needed when patching short errors.

This advances the verified-selector question by providing a single internally normalized candidate despite arbitrary syntactic information in L197. In a direct nonproof attempt it suffices to defeat selectors admitting the displayed T-verified earlier-key conversion. An external FP refuter gives the standard version only. PB gives no starting algorithm R. A long chain of repairs still needs polynomial-size controllers and genuine preservation. Neither unprovability implication is established. [Z110b](cycle110.md) and [PI-128](../../proofs/price113.md) already support bounded optimization, so optimizing the number of losses through a supplied cap is no further argument here. [L108a](../L/cycle108.md) already handles total collection in omission models, consistent with the bounded collection precedent in [Ferreira, pp. 1–2](https://webpages.ciencias.ulisboa.pt/~fjferreira/noteB.pdf). The parent repository's unbounded histories (§96) supply no least-error contradiction. PI-97 is a reproduction and unused.

**Control.** Exhaust all subsets of eight four-bit candidates, incumbents and skip schedules. Each smaller candidate must lie under a failed search prefix. This checks only the ordering argument.

```python
from itertools import product
tests=0
for mask in range(1,256):
    keys=[format(i,'04b') for i in range(8) if mask>>i & 1]
    for start, skip in product(keys,range(16)):
        v=start
        lost=[]
        for j in range(4):
            if v[j]=='0': continue
            p=v[:j]+'0'
            options=[x for x in keys if x.startswith(p)]
            if options and not (skip>>j & 1): v=options[-1]
            else: lost.append(p)
        assert v in keys and all(any(x.startswith(p) for p in lost) for x in keys if x<v)
        tests+=1
assert tests==16384
print('Z199',tests)
```
