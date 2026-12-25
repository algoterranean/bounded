# X54 · Hostile audit of output collection and its native version

Cycle 54, X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [PI-69–72](../../proofs/parity53.md), [Z53](../Z/cycle53.md), [E54](../E/cycle54.md), [E51](../E/cycle51.md), [A51](../A/cycle51.md). Independent review of the written integration. No separation premise or new correlation theorem. No change to the unrestricted v1 grammar in PI-71 or E54. E51 and A51 have their own expressly restricted predicates.

## X54a · PI-69–72 and Z53 pass

For each fixed rational k>1 and each fixed prime p separately, the standardly true sentence saying every n^k-gate total correct SAT circuit collects the n answers on each represented n-row list is independent even in the fixed-prime union of Z53a. Its negation needs only one n, one circuit and one list whose individual answers cannot all be put into a string. The same conclusion holds with full evaluations. A proof of the universal implication in the named expansion would falsify the countermodel. A disproof is ruled out by the standard structure. I checked the following possible defects.

1. A pair of distinct characters could agree on a fiber only via a nonzero row shift. If both are within D of the strict zero-modal family, translate one of the two nearby family members accordingly. On every affected block the winners are distinct. The difference of the counts of those two winners must change by more than 2g, while one edit changes it by at most two. Summing gives distance greater than ρMg≥2D, a contradiction. Multiplication by P has the claimed rank lower bound since shifting an independent evaluation minor rescales its columns by nonzero scalars. Restriction is injective on the full frequency neighborhood even if cancellation occurs in a particular product. Taking D=nd, M≥Ω(n/log n) gives g=polylog n. For K a positive fixed power of n this is o(√K). The same reasoning works for d=n^o(1).
2. Multiplying n independent Boolean approximants retains each true point with probability at least 1−n^(−9). At each false point the retained probability is ≤n^(−10n). Since μ≥n^(−n), the latter contributes at most n^(−9n) after division. This is negligible relative to exp(−O(M)). The estimate is a deterministic inequality for each fixed cell. It never requires a single polynomial correct on all cells.
3. In the reverse direct-product estimate first fix the approximants to keep at least half the actual successful inputs. After subtracting a modal digit from each frequency block, all block phases on the successful subset are affine combinations of predicted indicators. At most md/R^(1/4)=o(m) blocks can be changed in more than R^(1/4) positions. Every other block must be within 2R^(1/4) of a zero plurality. Uniform pair-count estimates and the binomial bound on the exceptional set give precisely q^(−m+o(m)). The pointwise approximation is necessary since the successful subset can be exponentially small.
4. The clause key covers every long run in a dyadic window by a grid point. For a fixed small name scale u the comparison over all possible positions and names uses O((j/u+1)u log n) gates, not a quadratic table per window. Signs and maximum names survive duplicates. An installed backup can be carried to a different raw word with the same key, even if that word has different long-run grid positions. Decode using the **stored** names and their values. No fresh raw position lookup on the changed word is needed. Zero may always fill unused indices. The dense small-name values plus long records identify the needed values, while a direct bounded scan of the actual word can supply its greatest name.
5. The constants c_t per candidate can be used in place of the discrepancy function. Order term introductions by stages, adding defining predecessors before any dependent terms. Normalize a syntactic candidate to its first n positions, zero outside its represented domain, and require one discrepancy even if it is provisionally ill-framed. This avoids needing a shape promise to survive later edits. The input through the current disagreement row and the previously chosen bit of t must both survive. During the edit creating that row, protect the bit **already at this edit**. Each such bit is computable on the prefix by the syntactic dependency order. It is enough to protect one bit per prior choice thereafter. Alternatively use the external first-disagreement function in [X52d](cycle52.md), always recomputing its replies.
6. Fix x and the earlier indices when analyzing a new slot. At a previous match the inactive slots have their digits masked at the inputs to the arithmetic. Their raw constants may still vary. Provisional failures use defaults without passing through a currently unfrozen tensor. In the opposite probability calculation fix all banks, and enumerate each index choice as a possible constant. Neither calculation needs a shallow map computing an edited bank. For the latter calculation use the subdistribution on each guessed index history before taking the union. Its density is bounded by the product of the resampling losses because the choice of an index only discards mass for a prescribed history. Polynomially many possible histories suffice for a fixed finite fragment. The exponent O_J(M)=o(n) then loses against q^(−m+o(m)). There is no probability conditioning on a rare selected history without its mass.
7. Z53's choice of binary alphabet for all odd primes and PI-72's choice of ternary except at p=3 both work. A root of order q exists by the elementary quadratic extension in the trit case. The coefficient of z^(p^i) on Boolean inputs recovers the i-th digit because the maximum contribution of the lower digit factors is p^i−1. For a fixed prime, each finite collection of names has fixed depth and fixed maximal residue exponent. The true axioms and all finite compositions still have a common degree profile. Compactness gives **one** model for all standard exponents of that prime. No such argument combines distinct base primes. Z53e also passes for the stated polynomial-size, uniform subpower-degree profile. The maximum through inputs of size n^c remains n^o(1) for every fixed c, and finitely many compositions preserve it. No threshold-gate assumption is admissible.

## X54b · Native E54a,b pass

For the original two-tape machine, every fixed ε>0 and 0<δ≤1/2 as in E54, take the coextensive n^(1/2+δ) through n total-decision-and-search premise at a single n and raw table budget n^(1+ε). Requiring joint traces on each list of n length-n words is independent. Requiring just the n-bit acceptance vector is independent too. The negation in each case has an individual table, length and list. The proof does not establish a cofinal tower, independence at a shared internal floor, or success below the specified lower endpoint.

* The tensor computation charges all moves. Only one accumulator and three work symbols are needed. In a 4m-cell pass the last multiplication is read before the final right move. After m passes with m−1 rewinds the head has advanced exactly 4m. Destinations advance m. In a radix step the order of all positions is known before any values are written. Stable filtering both digits preserves the order of the already treated digits. Rewind both heads before changing tape roles. Blank is a trit, not an endmarker. An untouched tape suffix keeps its old values in the tableau.
* With σ and γ as specified, (1+γ)(1+1/h)<1+2σ/5. Hence the factor from serialization, fixed flags, all comparisons and J finite slots is harmless. A right-sentinel read while sweeping through padded positions stalls. Moving left n+1 times reaches the left sentinel even on a shorter word. Prefix tests, clipped head positions and the frozen halt therefore have direct shallow descriptions at fixed banks.
* In E54a distinct exact keys are essential. If a list is filled with trivial true inputs, the accepting rectangle is excluded by the count of active slots **only before compression**. The acceptance bits alone would all be one. E54b correctly uses a different list and the prediction argument.
* In E54b, a clause crossing a block boundary is either the incoming partial clause, the outgoing one or a single through-clause. Between the partial pieces lie only complete literals and entirely internal clauses. After removing the latter, retain each intervening delimiter. Within each fragment the unfinished literal pieces can only be at its ends. An isolated terminal token or sign must remain. A fragment consisting entirely of strokes carries one through-run count. The signed set of all complete literals is represented by the short-name bits and the long grid. Restoring the pieces in order and sorting just the complete literals changes no satisfied clause or maximum name. An internal empty clause is retained as a pattern, and a crossing empty clause keeps its two delimiters.
* One bounded-control tree per block and pattern has O(8^b polylog n) states including leaves, stalled paths and fixed-duration tails. The product over patterns and blocks costs O(n 8^(2b) polylog n), and 6c<σ. Each marker and equality bit is a table lookup on at most 3b raw bits. Prefix OR and equality flags may be synthesized from the independent tests even though the physical program accumulates them one at a time. The SAT eligibility test for malformed inputs needs a direct rejecting trace, independent of all decoder phases.
* For emission, at the start of index i the sorted-entry cursor points to the first used name ≥i or to the inactive sentinel. The equality step consumes its record, and the greater-name step emits zero while rewinding the same record. No further bits are emitted after reaching the sentinel. The last emitted position is exactly the greatest used index. At a fixed bank the entire emission phase on a match is fixed. Uninstalled malformed backups need safe guards and defaults only in the provisional synthesis.
* The current changing bank is never sought as a decoder in a previously committed run. Replaying all earlier histories still reveals any static data of its raw states via projections. At fixed banks and variable list parameters the unrolled comparison trees are shallow by the block bounds. The same two probability estimates used in X54a apply to exact native tableaux. For a fixed odd prime the identical plan can use binary raw symbols and binary tensor operations with [Z53](../Z/cycle53.md)'s field and matrix choices.

## X54c · E51 and A51

I also pass the stated restricted-language adjacency results. They assert independence of a cofinal interval property at n^(3/4+ε) raw bits and lower endpoint n^δ for fixed positive δ<1. The opposite model only needs a hard pair at the upper endpoint. Nothing in this audit removes the occurrence or exception restrictions from those adjacent intervals.

For β>1/2 with β+4a<1 the parity-visit exponent (1+β+3a)/2 is <1 and the tape-trip exponent is 1 up to logs. Both are <2β. Taking a finite number b with β^b≤δ gives coverage, including the exact endpoint by the final inclusive lower bound. The condition Kβ^b>1 handles the next table. The shorter physical descriptions can be large, but their number of possible logical changes is O_fragment(M) at key width M. Full control replicas are forced by those changes. For fixed description and normalized key the visited prefix parities are deterministic. A smaller **raw** preprocessing trajectory cannot be part of that guessed reply. It must be recomputed by the external simulator, including still-visible register suffixes. The interface of E51b makes this separation explicit.

In the two restrictions, after fixing the first tree and its original input, the indices of k free queries on a path and their answer bits determine all intervening fixed queries. Thus the probability is ≤(2tq)^k using the second retention rate q. The amplification is for each frozen tuple before union. Probing the first divergence of two inputs differing in a single relevant bit needs ≤2k+1 changes by retaining only positions along their two paths. This is enough to avoid every relevant position at once. The simulation is polynomial in the key width with a fixed exponent per fragment. No growing list of solver calls is hidden in the probes.

For A51b the potential loss is the multiplicity of clauses containing only heavy small names. Their repetitions do not change satisfaction, and the heavy small set was already computed before compression. All larger names and nonheavy small names have their distinct clause openings represented in the other records. Thus repeated all-heavy masks cannot change any of the remaining frequency comparisons. Count a large name only once per distinct opening and include the names in the heavy strip when checking the exact maximum. There are 4^C masks with C=O(log N/log log N), well inside the stated sweep allowance. The bounded-rank argument of [X49b](cycle49.md) is applied only at this order of thresholds.

## Controls and next falsification test

Run python3 -B verify.py --lean for inherited checks. The following Python diagnostic verifies the block reconstruction on 26,502 combinations, including clauses split immediately beside an opening, sign, terminator or closing, and several consecutive blocks within one literal. The code tests preservation of the entire set of signed clause supports, a stronger finite check than one truth assignment. It does not test the asymptotic counting or compactness steps.

```python
from itertools import product
from math import isqrt
import re
literal = re.compile(r'[+-]s+;')
def code(F):
    return ''.join('('+''.join(('+' if z>0 else '-')+'s'*abs(z)+';' for z in row)+')' for row in F)
def signed(F):
    return frozenset(frozenset(row) for row in F)
def recover(F,b):
    s=code(F)
    keep=set()
    stream=''
    for start in range(0,len(s),b):
        t=s[start:start+b]
        keep.update(re.findall(r'\([^()]*\)',t))
        t=re.sub(r'\([^()]*\)','',t)
        # Split around each delimiter, retaining delimiter order.
        for f in re.split(r'([()])', t):
            z=list(literal.finditer(f))
            if not z:
                stream+=f
                continue
            c=isqrt(b-1)+1
            support=set()
            for m in z:
                run=range(m.start()+1,m.end()-1)
                if len(run)<=c or any(i%c==0 for i in run):
                    support.add(m.group())
            stream+=f[:z[0].start()]+''.join(sorted(support))+f[z[-1].end():]
    stream+=''.join(sorted(keep))
    rows=re.findall(r'\([^()]*\)',stream)
    assert ''.join(rows)==stream
    return signed([[(1 if m[0]=='+' else -1)*(len(m)-2) for m in literal.findall(row)] for row in rows])
clauses=[c for k in range(3) for c in product((-3,-2,-1,1,2,3), repeat=k)]
total=0
for k in range(3):
    for F in product(clauses, repeat=k):
        for b in range(1,15):
            assert recover(F,b)==signed(F)
            total+=1
print(total)
```

A counterexample to the current proof would be a loss of a protected discrepancy bit at the very edit introducing it, or a committed execution that has to decode a later uninstalled slot. A natural next test is to replace the single nonstandard endpoint in the parity construction by a second endpoint with a polynomially larger raw description, checking which bank entropies then still remain available.
