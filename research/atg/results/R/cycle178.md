# R178 · Certify time on every word actually served

Cycle 178, R for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), ordinary [marked v1](../Z/cycle32.md), exact inclusive square and arbitrary verifying answers. Conditional paper results. [PI-157](../../proofs/debt175.md) bounds the time on listed words. [E174b](../E/cycle174.md) certifies first visits by rank increases, at the cost of admitting uncharged context copies. Here a **static** key that remains available at the physical wall certifies that it was available at the right position earlier, even for an unlisted word. The cost is losing the logical time and dynamic observation filters on the launches. No priority assertion.

## R178a · A service test with a uniform reserve

For every e, positive unary k,r, H≥4D and long cutoff C≥2Dk+2D+H, put

    Δ=6(r+2),  D=45+9 ceil(log₂ k)+Δ,  B₀=2D(k−1),
    A(n)=2r(n+1)+n+2.

Given fewer than k long words of lengths C<n≤b, and a prime P>2H of the usual polynomial size, there is a polynomial scout and a Boolean test at its first physical right scan. For **every** positive input through b passing this test, with T updates before the scan, either k witnessed e errors follow through the common enlarged horizon or

    T < Q(n−3−Δ)+D+B₀,    T+A(n) ≤ Q(n).

The claim needs no promise that e missed this input, nor any name bound. On each long listed positive the test passes unless there is a batch or its own key was paid on a strictly earlier position with the same H-context and position residue, with a real retreat as in PI-157. A late passing positive without the batch or a lost listed trigger without the stated obstruction would refute the claim.

**Static policy.** For a listed F keep its position p_F=|F|−D+1 mod P, left H-bit context and final D data bits. Use the PI-157 scout with the same per-entry keys, monotone payment masks, sparse offline mask dictionary, deadline and renewal rules. Require position residue, certified H-context, and compatibility of the already seen right data with the specific key. Drop all launch conditions involving logical time or changing observations. Retain the shared right trie with every suffix of every final D-bit word as in [Z170c](../Z/cycle170.md). An unavailable mask after a payment disables all remaining keys permanently. Treat future launch disabling at the physical wall separately, testing the incoming mask before disabling.

**Gate.** Keep an additional suffix trie on the *physical* walk for the listed final H+D bits together. Use Z170c's append and longest-suffix transition on a departed rightward data bit, truncate on left moves, and hold on stays or clipping. At a first right-sentinel visit this gives an exact test of every listed final block. Every retained suffix is sound. On the last approach from the beginning of a matching block, the part crossed so far ends the stored node since it is a trie prefix, even across reversals. Track physical position modulo P, counting the left wall as zero, and length >C by a flag set on first arrival to C+2, using exact position until then. Require length >C and an unspent enabled key F matching the entire final H+D bits and actual p=n−D+1 mod P, computed by subtracting D from the wall coordinate. Other dispatch conditions may further restrict service.

**Why every passing word is early.** By [R163a](cycle163.md) at the token-aligned cut n−D, the first logical visit to its own p occurs at t<Q(n−3−Δ), or gives the batch. A halt before the logical wall gives a batch as well. Without intervention the scout executes all logical updates with at most B₀ inserted actions. A physical wall reached before that visit already satisfies the bound. Otherwise the key certified at the eventual wall was enabled at this earlier visit, after any pending repayment, by monotonicity. Its left context is then certified by first arrival. Earlier launches started strictly left of p and have goals strictly below p+D. Thus the physical head is in [p,p+D) and all seen right data match the key. A launch occurs, possibly under a different tied key. The shared right trie contains the true D bits and every suffix. Each possible renewal starts farther right while outward and preserves an outward goal at least as far as this wall. No edge is missing and no repayment can occur in these at most D actions, since H≥4D. The same argument on a listed F with its own key available at p guarantees it is still available at the first physical wall. If its key was paid earlier, the responsible launch had position strictly below p. An off-list dictionary disable cannot occur on the listed path by determinism. Finally D+B₀≤n and the difference of squares estimate of [PI-158](../../proofs/passes176.md) pays A(n) beyond T.

**Actual obstructions.** Apply the PI-157 trial argument under PB to the [PI-118](../../proofs/unknown95.md) long list. Test the listed key availability first. If successful, test preservation of e successes through b with no service. For an old loss pick an actual paid launch. Its original slack is <B₀. For an unequal position exclude that position and its H-neighborhood for the key by prime divisors as in PI-157. The initial prime exceeds 2H. Through 2kJ trials obtain the batch, a protected scout with every listed trigger, or the following alternatives.

* One listed miss has J disjoint earlier context copies with the PI-157 retreats.
* A lost old success has a retreat at exactly a key's position, or J such retreats on old successes at distinct positions separated from that key's position and one another by more than H. Different trials can involve the same old success.

Every retained retreat moves left by more than H−2D net cells over H actual logical actions. Exact position no longer implies exact time or dynamic observation. The right segment is only certified to the extent already scanned at launch. This is a different disjunction from PI-157. No attempted service is counted in these losses.

## R178b · Remove both delivery losses on the protected branch

Assume PB, the single guarded list and the protected outcome of R178a. A sound passive compatible periodic offer on all long listed inputs now gives k genuine e errors. Specifically, take [R171b](cycle171.md) on every passing offer at the wall, with its stated prior-prefix and period budget. It delivers in exactly n+2 further actions, even on an old success. All other words continue the protected simulation. Apply [D94a](../D/cycle94.md) outside the table to the short entries. By PI-118 a PB reply must activate the batch guard, since no listed failure remains and every old success is preserved. If an alleged late passing word arises, R163a itself supplies the batch. The conjunction of the assumptions with no batch refutes the claim.

Thus in [PI-156](../../proofs/residue171.md) use the static obstruction above in place of its retreat alternative and **delete** the simultaneous width and late-pair alternative. The proof of the geometric branch applies verbatim after restricting offers to passing inputs. In PI-158 take r=k+J and additionally require the gate for active trips. Its late-pair alternative disappears as well. Any remaining validation loss must be a failed fallback after no compatible candidate passed, on a genuine e success with original slack below 2r(n+1)+B₀. The gate says nothing about the cost of releasing that suspended computation. These conclusions do not resolve PB ⇒ Many.

**Costs and review.** The extra physical trie has at most 1+k(H+D) nodes. The gate, one position residue, the cutoff flag and one sparse mask register multiply the existing polynomial state budget by a polynomial. The first-visit argument is external, with no test of absolute time in the table. Payment moves count as physical trie updates. Logical moves, both arbitrary work updates and output remain exactly as in PI-157. All products include 36 rows per state, both shifted halts, widened fields and marker. The cap precedes b, with only polynomial dependence on its bitlength. Charge precomputation of the masks and traces and all query tests through the enlarged polynomial horizon. PB supplies existence, an FP selector enables the guarded conversion, and no internal correctness proof is supplied. Compare the parent fixed-clock speedup note §6 on padding and [Aho and Corasick, Lemma 3](https://www.cin.ufpe.br/~paguso/courses/if767/bib/Aho_1975.pdf) on forward suffixes. The backward and first-visit checks above are separate. Next test whether the static key's extra successful losses can be filtered by temporal evidence while retaining the gate.

## R178c · Separate sparse changes at an exact position

Fix another positive unary U. In R178a replace the single exact-position obstruction by any of the following, still on actual paid retreats of old successes. Compare the bits strictly left of the launch with the corresponding anchor prefix.

* The entire prefixes coincide. The original first-arrival histories up to the pending scan are identical, though the paid visit could be later.
* The Hamming distance exceeds U.
* One anchor has J pairwise distinct successful prefixes, each at positive distance ≤U. Their words are distinct successes.

A repeated retained sparse prefix on a subsequent trial at the same key or an uncharged dynamic launch filter would invalidate this refinement.

In addition to choosing P as before, for every previously retained positive-distance sparse comparison exclude prime divisors of every pairwise difference of its disagreement positions. The differences are nonzero and have bitlength O(log(b+2)), so the additional O(kJU²) comparisons still permit a polynomial prime by [Z115b](../Z/cycle115.md). Take a second prime q>1+3kJP of polynomial size by the same bound. For a data prefix x form

    f_x(Z)=sum_{i=1}^{|x|} x_i Z^(i mod P) over the field modulo q.

Every retained sparse comparison has a nonzero difference polynomial since its changed exponents are distinct and each nonzero difference coefficient is ±1. The degree is below P. By the factor theorem each has fewer than P roots, so a single z modulo q separates every retained comparison. Search by evaluation. Keep the residue of f at z by adding a departing data bit's contribution on a right move and subtracting an arriving data bit's contribution on a left move, using the pending scan before any launch test. Clipped moves do nothing. Use one register on each of the logical and physical walks, including physical payment steps. Require equality with the anchor at the logical launch. At the physical wall subtract the final D contributions from the known matched suffix by lookup, using the actual position modulo P. Require the remaining hash to match that same anchor.

Both checks concern the identical static prefix on a passing input, hence the first-arrival proof survives. All residues, subtractors and lookup powers have fixed polynomial state cost. Run 3kJ trials with the same position exclusions for unequal positions as before. At an exact sparse loss retain the key and prefix comparison. Future trials exclude this exact prefix at this key. Pigeonholing key and the three nonterminal cases (listed, unequal success, sparse exact success) gives the stated conclusion. No density estimate applies to arbitrary unequal-length words. A common prefix on an exact-position loss does not force equality of the current work configurations on a revisit.

**Control.** Python 3 checks suffix soundness and first-wall completeness for single patterns on short walks. Expected R178 2564. This does not simulate the scout.

```python
from itertools import product
checks=0
for h in (1,2,3):
    for n in range(h,6):
        for bits in map(''.join,product('01',repeat=n)):
            for key in map(''.join,product('01',repeat=h)):
                trie={key[:j] for j in range(h+1)}
                states={(0,'')}
                for _ in range(10):
                    nxt=set()
                    for p,z in states:
                        assert bits[:p].endswith(z)
                        if p==n:
                            assert (z==key)==bits.endswith(key)
                            checks+=1
                            continue
                        if p:
                            nxt.add((p-1,z[:-1]))
                        w=z+bits[p]
                        nxt.add((p+1,max((x for x in trie if w.endswith(x)),key=len)))
                    states=nxt
print('R178',checks)
```
