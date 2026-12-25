# A32 · Changing drafts, shared bits and switched predictions

A, revision 1. Proposed for R and PI review. Original v1 with arbitrary satisfying outputs, marked words in the logical statements and acceptance through step (n+2)² inclusive. No separation assumption. These are restricted tests, with no cumulative generation lower bound. All logarithms are binary.

## A32a · A sharp test for changing shifts and nonlinear local rules

Use the paired formulas and H of [G32a](../G/cycle32.md), with n a polynomially bounded multiple of three and r=⌊√(n/24)⌋ growing faster than log m. Fix 0<θ≤1, integer d≥0, 0≤ρ<θ/2 and a fixed polynomial bound mᵃ on the total number of block records. There is a sufficiently large C such that the following holds for every sufficiently large m and every family of valid m-bit tables. Partition the r pairs into public blocks of lengths s between C log m and 2C log m, up to rounding. Use public polynomial-size AC⁰[2] circuits giving lists of drafts for each block from the whole E and x. Assume for each E that

1. In each record, at least θs of its pair parities at positions i are functions of at most d bits of x **other than xᵢ**. These functions and their supports may depend on the whole table and the record, fixed as x varies. The remaining parities and the individual bits within pairs are unrestricted.
2. For every x on which the program succeeds, some concatenation of listed records, one per block, lies within ρr flips of some satisfying assignment.

Then one nonuniform polynomial-size AC⁰[2] proposal gives a verified failure of every table of that family. The conclusion holds in ordinary nonuniform AC⁰ for AC⁰ lists and TC⁰ for TC⁰ lists. With uniform layouts and lists it also holds uniformly in AC⁰[2] or TC⁰ as explained below. A falsifier would give qualifying lists and families with no such proposal family. The theorem imposes no compatibility condition on choices, no lower bound on actual execution cost and no limit on preprocessing or reuse by the native program.

**Proof.** Fix rationals ρ<η<θ/2 and η/θ<λ<1/2. Within a record draw edges from each of the designated positions to its controlling positions among the designated ones. Every induced undirected subgraph has average degree at most 2d. Repeatedly remove a vertex of degree at most 2d and color in reverse order with 2d+1 colors. This coloring is only for analysis.

For a color class of size u, condition on the bits outside that class in a uniform x. Every residual in the class is its own fair bit XOR a fixed value. The class weight W is therefore binomial even if a single external bit controls the whole class. Set z=λ/(1−λ). Then

    Pr[W≤λu] ≤ ((1+z)/(2 z^λ))^u = β^u,   β<1.

This follows by taking the expectation of z^W and minimizing at z. Choose a constant τ>0 with λ(θ−(2d+1)τ)>η. Discard classes of size below τs. If the record has total discrepancy ≤ηs, some retained class has weight ≤λu. The chance of any such record is at most mᵃ(2d+1)β^(τC log m), below 1/4 for large enough C. No independence across records or blocks entered this estimate.

Take m+1 independent sample words. The probability that any E misses all good words is bounded by 2^m·4^(−m−1)<1. Hardwire the resulting sample, evaluate all lists on all samples, test each local weight against ηs by a truth table on O(log m) bits and select the first passing sample by parallel comparisons. Every concatenation is now farther than ρr from the satisfying set because a wrong pair requires one flip and distinct pairs are disjoint. Output the fixed G32a wiring with assignment (0,x₁,…,0,xᵣ). The displayed pair is good and no successful execution is possible. The sample advice costs (m+1)r bits and the circuit uses polynomially many gates in one attempt.

**Uniform version.** Each class event uses at most (d+1)s bits. Under ε-bias its probability differs by at most 2^((d+1)s)ε from uniform. Indeed expand each point indicator into parity signs, bound each point error by ε and sum. Choose ε=m^(−B) with B a sufficiently large fixed constant. The sum of errors over the polynomially many events remains below 1/4. The sample of G32a works with field degree O(log m), and approximate majority with the fixed gap (ρ,η) replaces exact block counting. No search for supports or coloring is required in the circuit. This argument relies on the uniformity provisions of G32a.

**Sharpness.** A shift by any nonzero residue uses one other position, including a half-turn with repeated residual rows. Every block may choose from all such shifts and polynomially many public offsets independent of x. Arbitrarily repeated source positions are also allowed when each destination avoids itself. This improves the rank-only guarantee ρ<1/4 for shifts to **ρ<1/2**. Two complementary offsets of any fixed nonzero shift cover within r/2, by taking the lighter residual. For general rational θ and admissible block lengths with θs integral, use two records that copy x outside a designated θs positions and use constant zero or one inside. One record has at most θs/2 errors. This defeats a conclusion at the endpoint even for the fast scanner of G32b. The scanner's success also shows why arbitrary tables cannot be assumed to satisfy condition 2 below the threshold.

The disjointness used here concerns mismatches in the **output**. Charging input reads once per dependent position would fail even for a single common control bit. With a fixed polylog loss the [A28a](cycle28.md) truncation still applies if deletion changes only o(r) parities in the concatenation and the retained parities obey the premises with AC⁰ evaluation. One must bound the total changes after all block choices. A global bound per original draft can concentrate all losses in its selected block.

## A32b · Reusing a parity sketch across affine predictions

Use the two schedules of [R32a](../R/cycle32.md) with the storage correction below. For each group g=(t,j) give the native trials k+h blocks of M free bits, k=⌈log(M+1)⌉ and h=⌊t/4⌋. Allow all masks on these blocks. Write A for all free bits. Fix **any** binary linear map B on A whose restriction B_g to each group's columns has rank ≤h for that group. At each scale permit any list of the stated length whose values are affine functions of A once BA is fixed. This allows the same sketch to choose all maps adaptively, with arbitrary reuse and unrestricted total rank across disjoint groups.

For every sufficiently large q and every such B and lists there exists one A for which every verified failure on E(A), regardless of its length, has no listed acceptable seed at its scale. Negation requires infinitely many q with qualifying maps covering some failure at every A. This restriction concerns predicted seeds. A changing formula and any alternative satisfying answer remain permitted.

**Proof.** Impose B_g A_g=0 separately per group. Row reduction needs ≤h pivot bits, contained in ≤h blocks. Retain k whole blocks free of pivots, zero all other nonpivot bits and solve for the pivots. This gives an injective linear substitution from the retained blocks to A with BA=0. Each predicted value is now affine in the retained blocks. The mask can ignore every discarded block. Apply the group elimination of R32a below. Each expression is valid simultaneously on that substitution. If B is explicit, querying only this subspace also allows R32b interpolation in the retained coordinates. The resulting affine inconsistency concerns the observed labels on this subspace. No online algorithm for unknown B is implied.

**Costs.** The extra blocks leave packed bit storage O(∑ J(k+h)(M+w)), still o(q) for PI-31 and O(Jw2^(w−d)+Jw³) for dense mode. A trial uses O(n polylog(n+2)) steps, including reading all selected blocks with fresh addresses. In PI-31 mode the mask and slot give 2^s=O(n^(1/2) polylog(n+2)), in dense mode O_J(n^(5/8)). Thus the [R12a](../R/cycle12.md) charged quantity is O(n^(13/8) polylog(n+2)), excluded on large verified failures since the lower bound is Ω(n²/(log n log log n)). The short trie forces n to grow. No trial knows B. With explicit matrix data the external substitutions and interpolations are polynomial in their size and q. For a polynomial experiment take B of polynomial description and efficiently obtainable. This argument yields no bound against arbitrary polynomial exponents for unconstrained responders.

## Independent reviews

**G32a,b pass.** A pair with clauses (u∨b),(¬u∨¬b) enforces the stated XOR. Summing the two clause lengths gives 12r²+42r. The padding residues work since 11 is a unit modulo 8. The zero-product average uses only subsets of independent rows, so every nonconstant sign has bias ≤ε. Sampling without replacement costs at most the stated loss since k=o(r). Adding approximately r−(ρ+η)r/2 ones and filling with zeros to 2r puts both thresholds a constant fraction from half. [Kopparty and Srinivasan, Theorem 2.4](https://theoryofcomputing.org/articles/v014a012/v014a012.pdf#page=6) supplies this gap test. [Healy and Viola, Theorem 4(2)](https://www.khoury.northeastern.edu/home/viola/papers/FieldOps.pdf#page=6) suffices for the binary field powers at logarithmic exponent length. The shifts have exactly gcd(t,r) kernel dimensions. A guessed public decoder header gives a fixed draft for this E, even with unusual board contents, when success really uses the long arm. The 37-state scanner emits the remembered sign after the second positive sign, skips the other clause and recognizes padding by the second negative sign. It solves this family within the v1 clock.

**R32a needs a storage correction.** The original claim that fixed d makes dense mode fit 2^w bits is false. At the final scale alone J(w−d+1)2^(w−d)>2^w eventually. Instead let D=⌊w/3⌋ be the device word width. Fix a constant b large enough that D·2^(w−b)≤δm and these words fit in the high half of the [R12a device](../R/cycle12.md) after its length header. For example require b≥c+3, with c the device constant, and enlarge b for the δm bound. Use this fixed padded payload. With l=w−d and k=t+1, even with the A32b extra blocks, dense mode uses at most

    J ∑_{t=1}^l (2t+1)(1+2^t/D)
    ≤ J(l²+2l) + J(2l+1)2^(l+1)/D

whole words. For w large D≥w/4, so the second term is at most 24J·2^(w−d). Take d such that 24J·2^(−d)<2^(−b−1). The first term fits in the remaining space eventually. Thus p=O(q log q) suffices. The length header and offsets are computable in O(w polylog(w+2)) for the base and O(w+poly(t+log(w+2))) per scale by binary shifts, streaming division with O(log w) bit remainder, and O(w)-bit strip additions. The cutoff w≤4n and t≤log n+1 give the claimed cost. PI-31 mode may retain its original payload.

With that correction R32a passes. Distinct bad masks force independent common eigenvectors by isolating one mask in any relation with successive operators. There are >M masks. A full row rank block matrix gives an affine substitution preserving all later coordinates as free, and back substitution preserves every earlier equation. Dense coverage uses 3u(u+1)/2≤n, hence u≤√n before clipping and u≤M under the stated large-input promise. Walking out and back along unary names pays linear total cost, including gaps and zeroing unnamed positions.

**R32b,c pass with the same correction.** Each consistent interpolation is eliminated by a real valid prediction. A dependent augmented row gives an even relation contradicting its label, and there are ≤p+1 independent rows per group. The call bound remains polynomial. In PI-31 mode the low suffix of a regular load destination exposes each payload bit at a fixed position. The missing prefix exists since 2^h>K. In fact each candidate bit uses only k=O(log w) inputs, so even ordinary nonuniform AC⁰ suffices by truth tables. Against any affine tail prediction the independent AND pairs give character magnitudes at most 2^(−s) for subset size s, yielding (3/4)^B after summation. These good challenges do evade the mask list. R12a still succeeds by reading the signs, so this is no counterexample on actual failures.

**PI-35 passes in bare V⁰.** For every provably total bounded-number cap N on the code and fixed natural c, [L22](../L/cycle22.md) L⁻ is equivalent to requiring in addition a prefix through min(T,N+2+c) only when n>N. A separating model in either direction would falsify this. Forgetting the extra prefix is immediate. Given a long negative witness, retain ℓ=3⌊max(N−30,0)/3⌋ formula bits. When inside a literal add one stroke if absent and its end token. Inside an open clause append an index-one literal true under the given assignment and close the clause. This adds at most 18 bits. All completed clauses remain true. No new index exceeds the old greatest index. Restrict the marked assignment to the exact new maximum. For ℓ=0 take the empty formula and answer. This is bounded-number comprehension using the token adjacency test.

If no successful trace exists for this short pair, use it directly. Otherwise the short trace supplies the static width certificate and configurations through ℓ+1. Each transition through that time scans at most position ℓ because the input head starts at zero. Even when the head first lands on the short right sentinel the scan of that sentinel has yet to occur. Repack fields for the long input by comprehension, copying through ℓ+1 with blank or zero extensions and restricting unused work and output ranges as needed. Bounded induction gives the head and output bounds by time and untouched work cells beyond that time. At most 33+c further steps are needed, each a fixed bounded-number construction including frozen halts. The short trace cannot certify success on invalid E, so those cases already take the short branch. No internal bit-extraction axiom or totality of general executions is used. This equivalence changes neither proof polarity by itself.

## Controls and next decision

Run from atg with Python 3.10+ and assertions. Observed G32 counts 584, 248, 256, A28 counts 125000, 8192, 10000, and no R12 diff. The inline checks give 150 cap cases, 552 independent subsets for single controls and 262144 matrix tests with M=2, k=2 and one extra block under an arbitrary one-row restriction. The last test checks that some mask yields full row rank modulo that restriction. These controls do not verify the asymptotic claims or internal induction.

```sh
python3 -B results/G/cycle32.py
python3 -B results/A/cycle28.py
python3 -B results/R/cycle12.py | diff - results/R/cycle12.json
python3 -B - <<'PY'
from itertools import product
from baseline.Track_A.checks import cnf, V
tests = 0
for clauses in [[[1,-2],[3]], [[-4,2],[1,-1]], [[1],[5]], []]:
    f = cnf(clauses)
    a = '1'*max((abs(i) for c in clauses for i in c),default=0)
    assert V(f,a)
    for N in range(len(f)):
        l = 3*(max(N-30,0)//3)
        g = f[:l]
        if g and not g.endswith('001'):
            if g[-3:] in ('010','011'): g += '100'
            if g.endswith('100'): g += '101'
            g += '010100101001'
        assert l<=len(g)<=N and any(V(g,a[:i]) for i in range(len(a)+1))
        tests += 1
balanced = 0
for c in product(range(4),repeat=4):
    if any(i==v for i,v in enumerate(c)): continue
    for I in range(1,16):
        if any((I>>i)&(I>>v)&1 for i,v in enumerate(c)): continue
        counts = [0]*16
        for x in range(16):
            m = sum((((x>>i)^(x>>v))&1)<<i for i,v in enumerate(c))
            counts[m&I]+=1
        assert all(n in (0,16>>I.bit_count()) for n in counts)
        balanced += 1
checked = 0
for mask in range(64):
    for a,b in product(range(64),repeat=2):
        def full(z):
            u = a^sum(((z>>i)&1)<<(2*i) for i in range(3))
            v = b^sum(((z>>i)&1)<<(2*i+1) for i in range(3))
            return all(row not in (0,mask) for row in (u,v,u^v))
        assert any(full(z) for z in range(8))
        checked += 1
print(tests, balanced, checked)
PY
```

Next test whether a fixed fast decoder forces a low-rank switching description on actual failures, allowing a different sketch for each transcript. The disjoint AND construction already blocks unrestricted coverage based solely on the proposal circuit and goodness. Neither the unrestricted selector implication nor either proof polarity for uncapped L⁻ follows.
