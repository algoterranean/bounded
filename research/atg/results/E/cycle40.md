# E40 · One native table for a supplied list

Cycle 40, E, revision 1. Proposed proofs awaiting independent review. Use [v1](../../Geometry_and_Independence.tex), [L22](../L/cycle22.md), the [work order](../../baseline/Track_A/WORK_ORDERS.md) and [claim template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Write B for an indexed rectangular array of J good marked pairs with explicit row lengths, zero padding and bounded-number projections. The program sees only the formula. Success at any output accepted by the verifier counts. All claims are unconditional.

**E40a.** For each standard positive integer K, bare V⁰ proves that for all sufficiently large N, all 1≤J≤N^K and **every** B of formula lengths at most N, there are one valid E and an array of J complete successful traces on B, with raw table length at most

    20000(K+1) J √N.

Use squared integer inequalities. The negation of the arithmetic assertion is that for arbitrarily large N some allowed J and B admit no such joint witnesses. We give bounded-number bit definitions of the witnesses, hence also uniform AC⁰ synthesis.

**E40b.** For each such K there is a model of T₀, hence also of V⁰, in which for all sufficiently large N divisible by three and every 1≤J≤N^K there exists B of formula lengths **exactly** N such that

    ∀ E with raw length ≤ J √N / 1000
       ∃ i<J   ∀ Z   ¬Succ(E,B_i,Z).

Restricting to marked valid tables makes no difference. The negation inside a structure requires cofinally many such N with an allowed J for which every B admits a short E and a successful trace separately at each i. Thus a proof of that negation in T₀ would refute the model claim. The external circuit bound below also rules out general nonuniform AC⁰ table-and-history synthesis at this smaller budget. Neither proof establishes the actual deterministic infeasibility of a short table on arbitrary supplied lists.

## E40a proof

Use [E39a](cycle39.md) and its bounded power and word constructions from [L35](../L/cycle35.md). Its record for sufficiently large length n uses at most 25 M_n/h_n states with M_n=2^h_n the least power of two whose square is at least n. Its preparation, scan and emission cost O(n log(n+2)) steps and all tableau fields have bounded-number definitions. Each record prepares its own work tapes from blanks, takes the input from the left sentinel and needs no other preprocessing by the running machine. The two streams store the supplied values through index 2M_n and at every M_n-th token lying inside a run. Every longer run hits such a mark. The last tape scan through the greatest used name emits correct bits for all used names and fills any remaining holes. We relocate these states, translating local destinations and halts to global ones.

**A direct index for a compressed binary trie.** For now consider only words longer than a fixed large standard cutoff b. Collapse identical formulas by taking their least row index. Order distinct formulas lexicographically with the end symbol # below 0 and 1. For any nonempty prefix class of distinct words, use the singleton row as a leaf if possible. Otherwise let p be the length of their longest common prefix. Split by symbol at position p+1, allowing an ending word as one child. Name this branch by the index i of the greatest word of its *least* nonempty child. Its immediate lexicographic successor in the entire list of distinct long words exists and lies in another child of this class. Indeed the class is an interval and there is no word between adjacent children outside the interval. These neighbors recover p and the whole class by their longest common prefix. Thus a branch is recoverable from one row index, with a separate tag for leaves. Unused labels need no compact ranking.

Root, branch recovery, children, duplicates, comparison of literal input bits and first disagreement are all bounded-number tests. For example a successor is a greater representative with no intermediate one. For each nonempty child apply the preceding rule once to its defining prefix to choose its label. This does not recurse through the trie. For a listed long word after a bits the correct label is obtained from the class agreeing on those a bits, including any word ending exactly there. For a branch p>a the next bit leaves the class unchanged. At p=a the next bit selects the corresponding child. At the sentinel the current leaf or the ending child supplies the unique representative. This proves the invariant by bounded induction on a. It also supplies the label directly at every time without computing the number of ancestors or iterating adaptive table lookups.

**Variable sweep clock.** The clock must depend on the actual formula length n. Charging even log N steps to each bit of a much shorter word could break the native deadline. A fixed full trie handles n≤b using a satisfying answer for each satisfiable word and rejection elsewhere. Branch on the right sentinel at those lengths and accept after at most 2n+3 steps including output. This finite dictionary is independent of the list. On seeing bit b+1 rewind to the left sentinel without touching the work tapes. From there initialize tape A with the single digit 1 at cell zero and advance the input one step. This takes a fixed O(b+1) prefix including the short guard. The long route uses tape B only after selecting the record.

For bit r=a+1 keep the positive counter r in little-endian binary starting at zero on A, with a blank immediately after its high bit. Write w(r)=1+⌊log₂ r⌋. The head starts at cell zero. The control holds the current label.

1. In w(r) steps sweep right over the old digits. Increment by ripple carry and concurrently test the **old** digits for equality to the branch constant p+1. Its digits are hardwired by label and sweep cursor. Leaves skip the comparison. The input bit stays under the input head.
2. At the blank, test the old width too. Append a high one on overflow only. If the comparison succeeded take the indicated child, otherwise retain the label. Move left one cell.
3. Return the remaining w(r)−1 cells to zero and spend one step there advancing the input. Retain only the new label and return cursor for this sweep.

The total is 2w(r)+1. At the sentinel take the ending representative as above. In a stationary input phase erase the w(n+1) digits by a right sweep and return the same distance from the blank. Rewind the input n+1 positions and dispatch from its left sentinel to the selected local start. Both work tapes and all heads now have their initial values. The added cost is O(b+1+n log(n+2)), with constants independent of b except for the single O(b+1) term. Choose b standard and large enough that on every n>b this and E39a fit within the inclusive (n+2)², using b+1≤n. The exponential number of short trie states is a fixed constant charged below.

**Synthesis and resources.** Before bit a+1 the scan has used exactly

    a + 2 ((a+1) w(a) − 2^w(a) + 1)

steps for a≥1 and zero for a=0. The formula follows by taking first differences, including at a power of two. Bounded search inverts this clock. The counter at sweep start is r. After j processed digits it has the low j digits incremented modulo 2^j with remaining digits unchanged, and carry exactly when those old digits were all ones. Compare those old digits to the first j digits of p+1 for the equality flag. On return the word is r+1. The head positions follow the stated sweep distances and the label is given by the prefix invariant before or after the comparison. The final erasure and rewind use affine cursors. Dispatch to E39a at this bounded time and translate its full time-indexed fields for the selected representative. The formula is identical even if the given row had a different satisfying assignment. Output padding, the frozen halt, static widths, state digits and work-cell bounds are those of L22 for the **global** q. This describes the whole rectangle at each time, including the short guard and its fixed dictionary. Consecutive-row checks follow the increment equations, prefix invariant and E39a local checks. One bounded comprehension with an extra row index gives the padded array of full traces. No induction collecting strings is needed.

Put h=h_N and M=M_N. Allocate J identical intervals of ⌈25M/h⌉ states, since 2^t/t is nondecreasing for t≥1. Spare intervals or tails reject. Thus variable record lengths require no prefix sums. Other controls use O(J(h+1)) states plus a constant depending on b. Only label, phase, direction, one cursor, carry and comparison flags are needed. Use disjoint intervals and mixed radix coordinates as in E39a. Each of the 36 rows per state copies scanned symbols unless modified above, rejects impossible cases, and uses the bounded tests for its destination. For large N,

    q ≤ 30 J M/h,   ⌈log₂(q+2)⌉ ≤ (2K+2)h,
    m = q+1+36q(⌈log₂(q+2)⌉+12) ≤ 20000(K+1) J √N.

Indeed J≤2^(2Kh), M<2√N and h≥12 eventually. The extra controls and constant are absorbed by the fixed polynomial versus bounded power induction of E39a. L22's certificate uses the translated labels 0 through q+1. Every work cell fits inside the actual time rectangle, including E39a's M_n² positions. At most O(J(N+2) log(N+2)) total live steps are spent across the J independent runs. Constructing the table and padded arrays from the list uses polynomial size in N at fixed K by the displayed bounded tests. No string parameter or scheduling advice beyond the supplied list is used.

## E40b proof

**Independent formulas.** For all large N divisible by three take R=4⌊√N/400⌋. In each slot use J independent copies of the [PI-45](../../proofs/common-failures.md) code construction with this R. Its base length is ≤100000(R/4)²≤5N/8. Padding to N by eight- and eleven-token tautologies is possible by the residue argument there. Each formula has independent uniform bits u(i,0),u(i,1), linear-code selectors z∈D of length R, and the unique running parity for the chosen bits. The supplied selector σ is independent uniform in D, with dimension at least R/2 and distance ≥δR. The degree-three to degree-six matching proof in PI-45 uses only that R is sufficiently large and divisible by four.

At fixed formulas and unplanted generation bits u, each deterministic E supplies at most one tuple of output selectors on the J formulas, regardless of how the eventual E is chosen. Over all codes of length ≤m=⌊J√N/1000⌋ the probability of any simultaneous match to the supplied selectors is at most

    2^(m+1−JR/2) ≤ 2^(1−J√N/400)

eventually, using R≥√N/100−4. A match requires actual successful outputs at every entry, not a statement that a shallow trace exists. This argument also covers coincident formulas.

For an alternative success in any one entry fix every random bit except its R unselected bits. Its assignment is fixed and its formula is a projection with constants and negations of the free bits. For any proposed polynomial-size fixed-depth pair of table and trace circuits the test for successful output with z≠σ and the extracted z and final parity are shallow by L22. By [Rossman, Theorem 3 and pp. 1:2–1:3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol137-ccc2019/LIPIcs.CCC.2019.1/LIPIcs.CCC.2019.1.pdf#page=2) regularization at fixed depth gives polylogarithmic criticality. To recall the PI-45 argument, at base size W with W≤N≤W^d for fixed d, choose an inverse polylogarithmic free probability ρ with ρ times criticality ≤1/2. If local sensitivity exceeds 4 log²(W)/ρ, with probability at least half a random restriction around that input preserves ≥⌊log² W⌋ sensitive coordinates. Its decision tree depth must be at least that large. Thus except with superpolynomially small probability every displayed output bit has sensitivity at most L=4 log²(W)/ρ by the restriction bound and polynomial union. On an alternative success each of ≥δR flips at differing coordinates must change the flag, change the codeword in ≥δR places, or change the final parity. Those account for at most 2L+L/δ flips together, impossible eventually. Taking W=N proves that even polynomial lists of fixed-depth table-and-history generators have vanishing joint success probability at the small budget.

**Separate missing traces.** To get the stronger internal quantifiers use a nonstandard base W and for every standard d≥1 one array constant containing all slots W≤N≤W^d with 3 dividing N and 1≤J≤N^K. A slot is a J-list, projected by a bounded formula or named AC⁰ function. Use independent samples even between overlapping arrays. Impose the size and goodness conditions and W larger than every standard integer. Starting with these constants, for each array and each tuple of ground terms N,J,E add a fresh **number** constant i, bounded unconditionally by W^(dK), required under the slot and table guards to satisfy i<J. Under those guards require ¬Succ(E,B_i,Z) for every ground trace term Z, including those using the new constants. Iterate the introduction of indices through all finite stages so that every tuple is covered. Include all exclusions in the final language.

For a finite fragment take W large and consider every permissible slot and every assignment of the finitely many index constants within their bounds. These ranges are polynomial in W at the fixed finite fragment. At each assignment the ground table and trace terms are nonuniform AC⁰ circuits in the arrays. The alternative-success estimate applies to every such pair, every slot and every row, with all outside randomness frozen. Union over these polynomially many choices **before** selecting witness indices. Separately exclude simultaneous planted matches by the counting estimate over all programs at each slot. Both exclusions hold together for some arrays. Now choose the index constants in stage order, taking zero off guard and otherwise any row where the actual E failed a planted match. At that row an internal successful trace term would give an alternative success already excluded. Thus all the requirements are finitely satisfiable. This ordering never assumes the witnessing index itself is computable in AC⁰.

Compactness and the [L22 term hull](../L/cycle22.md) give a T₀ model, with bounded-number absoluteness and every number bounded by some standard power of W. Every required N,J therefore occurs in an array and every E has its own internal index witnessing failure against all internal traces. The index argument avoids needing any collection principle for the successful traces.

## Interpretation and checks

The scale J√N is tight up to constants for uniform shallow synthesis on arbitrary polynomial lists at fixed K. At N near c m² a fixed table budget pays for only boundedly many independent worst-case demands by this method. H40-SQUARE allows an arbitrary finite number of terms and their challenges depend on the final table and earlier traces. E40a supplies no self-consistent table for those terms. E40b supplies no lower bound on real programs with unrestricted trace production. The next test is whether *dependencies* in a self-consistent dialogue can force many selected words to share one E39a record. Neither a standard separation nor an independence result for H40 follows.

Run `python3 -B verify.py --lean` in atg for inherited controls. For an independent finite check of branch addressing and timing run the following with Python 3. It should print `32767 lists checked`. This tests prefix identities and the clock, without formalizing the proofs.

```python
from itertools import product
words = [''.join(s) for k in range(4) for s in product('01',repeat=k)]
for mask in range(1,1 << len(words)):
    B = sorted(x for i,x in enumerate(words) if mask >> i & 1)
    for x in B:
        C = B
        for a in range(len(x)+1):
            assert C == [y for y in B if y.startswith(x[:a])]
            if len(C) == 1:
                assert C == [x]
                break
            p = next(j for j,(u,v) in enumerate(zip(C[0]+'#',C[-1]+'#')) if u!=v)
            i = max(B.index(y) for y in C if (y+'#')[p] == (C[0]+'#')[p])
            assert B[i+1] in C and (B[i+1]+'#')[p] != (B[i]+'#')[p]
            assert C == [y for y in B if y.startswith(B[i][:p])]
            if a == p:
                C = [y for y in C if (y+'#')[p] == (x+'#')[p]]
        assert C == [x]
t = 0
for a in range(1,100001):
    w = a.bit_length()
    t += 2*w+1
    assert t == a+2*((a+1)*w-(1<<w)+1)
print('32767 lists checked')
```
