# X52 · Failure to collect just the answer bits over parity arithmetic

Cycle 52, X for independent PI, G and L review. Use [contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [G51](../G/cycle51.md), [PI-54](../../proofs/total44.md), [PI-62–64](../../proofs/aggregation50.md) and original [v1 syntax](../../Geometry_and_Independence.tex). No change of machine, no separation premise and no native algorithm. The argument is conditional on the stated recent preprint theorem. No claim of priority. The simple complete-vector argument is the PI's, while the output-only strengthening uses the key compression and direct product below.

## X52a · Review of G51 and the complete-vector argument

For a valid ordered binary circuit D at an admissible n, let Point mean that every n-bit word has a complete internal evaluation, accepting precisely on existence of an internal verifying v1 assignment. We allow each wire, including unused gates, to be read. The cap condition is existence of t and arrays doubling from one to a number ≤n in t steps and multiplying from one by n for t steps to a number ≥q, where q is the gate count. Use ordinary bounded tests on supplied arrays. Do not demand a number equal to the entire maximum n^floor(log₂ n). Frame all tuples and raw words, including trailing zeros. Let T₂ here denote the true universal nonuniform AC⁰[2] expansion, with unary cost for numbers. This local theory notation is unrelated to the eventual quadratic sentence.

Consider the assertion that for every such n,D satisfying Point and the cap, every represented list of n length-n words has a common string of full gate vectors. This sentence is true standardly by ordinary finite concatenation. Its negation supplies one such n,D and a list with no joint vector. The asserted independence is over T₂ and its V⁰(2) reduct. The upper test and premise are internal, and the sentence is universally quantified over these data but **not** asserted to be universal open in the technical sense.

**Imported fact.** I checked [Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola, Exponential Correlation Bounds for Polynomials, arXiv:2609.28839v2, Theorem 1, PDF p. 2](https://arxiv.org/pdf/2609.28839v2#page=2). It gives the absolute signed-correlation bound (4d/√ℓ)^k against Boolean-valued polynomials of total degree at most d over every field for XOR of k disjoint odd ℓ-bit majorities. We use F₂. This checks the statement and its hypotheses, without claiming independent certification of the entire preprint.

G51a's coset argument passes. Character support weight is subadditive, and the restriction of distinct characters to the kernel can coincide only if their indices differ by a row word. The F₂-linear projection in the sharpness example need give a one at only one off-kernel point. In G51b, fixing all bits outside a selected XOR and averaging is valid for the polynomial correlation. The error probability of the approximation is bounded by a union over gates on their exact wire inputs. G51c must use a **separate entry mask per slot before the majority circuits**, with no hidden computation in input-dependent routing. At an installed prefix all enabled adder values are constants conditional on their enable. Disabled entries are zero even though the original raw bit constants themselves can be seen. Full answers can change after a new slot is edited. The monitor must preserve earlier normalized query words and replay their full answers against the edited raw bits. Preserving those answers literally would expose the entire new bank.

For the complete-vector counterexample, at sufficiently large admissible n use n distinct true words. For example use ⌈log₂ n⌉ eight-token tautologies, orienting the complementary literals in each according to the index bits, then fill the tail with eight- and eleven-token tautologies. List bits can be supplied by nonuniform lookup at n. Every row has a trivial internal assignment. The finite construction with J queried slots recognizes at most J distinct accepting words if keys are the full n-bit word. For n>J, no ground vector in the standard realization can be an accepting joint evaluation on this list. Add this exclusion for each ground tuple. In the hull every row must accept by Point, so the excluded vectors suffice. **This proof alone does not exclude an output string.** The all-ones string works for this list.

## X52b · A key of o(n) bits for unrestricted v1

We need to pay only o(n) bits of entropy per installed slot, although raw queries have n bits. This is possible even for unbounded width and arbitrary occurrences.

Take J₀ a power of two comparable to (log₂ n)/20 and at most (log₂ n)/10. Index intervals by token positions starting at one. Reserve a malformed tag and on failure use a common invalid key. For a passing word use the following data.

1. For each possible sequence of fewer than J₀ tokens record its presence as an entire clause. This uses O(8^J₀) bits. It retains empty clauses. An empty conjunction has no records.
2. For every dyadic j≥J₀ through the token budget, allocate a fixed record at each multiple p of j. A clause with token length in [j,2j) is stored at its **first** such multiple. It includes both delimiters. The multiple exists and no two clauses at this scale share one. Use a presence flag and zeros for vacant records.
3. Let b=ceil(√j). In the record store both signs' presence for each name 1,…,b. Allocate one field for each multiple of b in [p−2j,p+2j] clipped to legal token positions. If that position is a stroke in a run of length >b in this clause, include its sign, its binary length and an occupied flag. Otherwise zero it. Every such run has an anchor. Multiple copies change no truth value. The binary length field here stores the name value itself in binary, requiring O(log(2j)) bits.

Every signed literal of every clause is reconstructed, ignoring repeated occurrences and order within the long clauses. The short part can drop repeated clauses. Equal keys have the same satisfying assignments with the same greatest name. The malformed tag always rejects. Length is bounded by

    O(8^J₀ + ∑_{dyadic j≥J₀} (n/j) √j log(2j))
       = O(n log log n / √log n) = o(n).

At most √(2n) distinct names can appear in the whole word, since the strokes alone cost at least 1+⋯+v when v names occur. Store a canonical witness as a sorted list of distinct names with values, a valid bit per row, and a length. Use an actual satisfying assignment with gaps set to zero. This costs O(√n log n) bits. Expansion by equality and OR recovers a word through the maximum name, including the empty case. For the same key a valid record always remains a valid witness.

**Actual gates.** Compute each bit of this key by fixed-depth polynomial tests. The grammar is local. Short-clause presence ORs over all starts. A long record enumerates both endpoints, checks absence of delimiters strictly between them, length range and first-grid ownership, then enumerates run starts and ends guarded by sign, strokes throughout the interval, and run terminator. Anchor membership and its binary length digits are fixed position comparisons. Even direct replication is polynomial. There are O(n) output bits, O(n²) endpoint pairs, O(n²) run pairs and O(n) positions in interval tests. Using O(n^8) gates is a loose bound for this stage including formatting and repeated tests. Convert every large AND or OR into a binary tree. Every intermediate wire is the same bounded-depth test with a subset of that gate's children. External synthesis is ordinary AC⁰ using a constant number of layers, independent of all bank sizes. The physical count of the preprocessor is not claimed to fit n².

## X52c · Joint prediction bound

Let x have m independent blocks of odd length b, and let M(x) be their m majority bits. For fixed h and polynomial size, any m-output AC⁰[2] circuit C on x satisfies

    Pr[C(x)=M(x)] ≤ 2 ((1+4d/√b)/2)^m,

where d=(O(log n))^h suffices when m,b and the circuit size are polynomial in n. For clarity this includes nonuniform constants and circuits on all blocks jointly.

Replace each OR by one minus the product of complements of O(log n) independent random binary linear forms on its children, with enough forms for a union over every gate. Use complement for AND, exact parity and NOT. At each **fixed x**, with probability at least 1/2 over the construction all output polynomials P agree with the circuit. Thus half of C's joint success is at most the expected joint success of P. An average error approximation followed by an additive inverse-polynomial error would not suffice.

For fixed P use the exact Fourier expansion of the event P=M,

    Pr[P=M] = 2^(−m) ∑_{S⊆[m]} E (−1)^(⊕_{i∈S}(P_i+M_i)).

For every nonempty S, condition on all blocks off S. The sum of the selected P_i is still a degree-d polynomial over F₂. The imported theorem bounds the absolute expectation by (4d/√b)^|S|. Summing binomially proves the claim. Take m=n and b an odd integer of order n^(1/6). Then the bound is 2^(−n+o(n)) for each fixed circuit profile.

## X52d · The output-only assertion is also independent

Replace the joint gate string in X52a by a single marked length-n word whose i-th bit agrees with D on row i. The weaker assertion is true standardly and independent over both indicated theories, conditional on the imported result. Its failure says that every candidate string disagrees on some row, although the device has every individual evaluation. No supplied SAT labels or simultaneous assignments are assumed.

**List.** For the independent input x of X52c, row i is a v1 CNF of raw length n, satisfiable exactly when block i has majority one. Use b input variables pinned individually by unit signs. Compute whether ≥s ones occur among the first t entries by the recurrence

    Z(t,s)=Z(t−1,s) OR (x_t AND Z(t−1,s−1)),

with zero-th thresholds true and impossible thresholds false. Encode the O(b²) gates by ordinary binary AND/OR equivalences and force the final threshold true. Use consecutive positive names. The unary cost is O(b⁴) tokens. Pinning signs do not alter any lengths. Pad to exactly n bits by the tautologies above. Each row bit is constant or a literal of x. Thus the represented list is available by shallow maps of x. The external truth of each row follows in the standard structure by evaluating the recurrence. A nonstandard full solution of the whole array is never assumed.

**Hull obligations.** Use one designated circuit and its evaluation function G on all ground strings as in G51c. On acceptance supply a verifying assignment, on rejection exclude any verifying internal assignment by the universal tests. Include a new marked generator x. Add an external witness function I(Y) giving a row index, and require for each ground Y of the right shape that G evaluated on the row at I(Y) disagrees with Y there. Include the extra evaluations in the finite list and allow ground terms to nest both functions. The new symbols belong only to the construction, without extra comprehension or induction for them. At finite standard lengths interpret I as the first discrepancy with M(x), defaulting to zero for equality or invalid input. For fixed x this is a shallow function of Y, even when Y depends on all the raw constants.

**Resampling bound.** In a finite fragment use one slot per ground evaluation call, all evaluated in topological order. The physical device first computes X52b's key, then compares each enabled decoded key, stopping on the first match. G obtains a witness by projecting the corresponding decoded record from its full wires. Use fixed defaults off valid lengths and off installed matches. A repeated key may correspond to a different raw word, but has the same satisfaction test and witness. Choose a deterministic canonical record at each step, including activation, decision, key and witness. At fixed x and frozen other banks, test the normalized raw words through the current call plus the guards on earlier matches as in G51c. Full vectors are recomputed. The number of monitored bits is O_fragment(n), while the target record length L is o(n).

Choose the depth h for the monitor before choosing the raw bank exponent. Every old operation has fixed depth, with length selection by a bounded number of parallel comparisons and ORs. The preprocessing wires have depth bounded independently of the majority-bank exponents in the external synthesis. For fixed banks a decoded wire is a constant conditional on its enable. The masked adder histories therefore require no threshold gates in the monitor, including on the off-path defaults. The only unfrozen bank in earlier truncated histories is disabled or skipped, and its raw constants are projections. Install G51b with 10n² disjoint majority blocks per bit and odd length above 64(10n²)^(2h). Physical gate count is polynomial in n for this fragment. The cap arrays may use a fixed large standard t per fragment.

Start with independent uniform x and all banks. Drop rare cells of conditional measure <2^(−n²) as in G51c. Within each remaining cell the required record has relative measure ≥2^(−L−1). Resample conditionally, preserving query words, earlier matches, and the current key. Conditional on x and the other banks the density upper bound increases by at most 2^(L+1) at each step. At the end, with J fixed calls, total discarded mass is at most

    J 2^(J(L+1)+O_J(n)−n²) = o(1),

and density relative to the original product is at most 2^(J(L+1))=2^o(n). The actual SAT bit and assignment on each encountered row are now correct standardly. These costs include all branches on the inspected ground terms. Unqueried keys may be wrong.

**Avoid all candidate bitmaps.** Return to the original product measure and freeze *every* bank. On any x, the actual decision circuit and its full gate values have shallow external synthesis as functions of the word. The preprocessor is shallow at each wire. Within each bank raw values are constants before masking, and the enable flag selects between two constant histories. Even off installed matches, G can use shallow projection and defaults. Composition over the fixed ground terms preserves constant depth and polynomial size. Every I-call has fewer than n+1 possible replies. Guess those replies, including hypothetical inconsistent guesses, before forming the circuit for any candidate Y. This costs at most (n+1)^O_fragment(1) choices. There is no need to guess candidate formulas, decoded keys, or full vectors. A correct replay has one of these guesses.

By X52c and a union over the guesses and the finitely many ground candidates, probability of any equality Y=M(x) is at most 2^(−n+o(n)) for these fixed banks. The same bound holds under the initial product. Multiplying by the final density bound leaves o(1). Hence a surviving finite realization avoids every equality. For each obligated Y the actual I(Y) points to a discrepancy, and the extra queried evaluation at that row gives exactly the standard bit there. This is why no assumption about the internal existence of majority computations on arbitrary tuples is needed.

Compactness and the ground hull now give all required individual evaluations and no internal joint bitmap. Every internal candidate is named by a ground term. A common full evaluation array would project the forbidden bitmap by bounded comprehension. The countermodel uses one nonstandard length and does not refute eventual assertions with an arbitrary internal threshold.

**Variant.** For every fixed rational 0<α<1/2, one can instead use m=ceil(n/(log₂ n)^α) rows rounded upward by the represented logarithm. The key length remains o(m), and the bound of X52c is 2^(−m+o(m)). The floor witness for the logarithm can be a short doubling array through the last power ≤n, followed by a failed next doubling. A projection to any larger list capacity follows by duplication.

## Review and reproduction

The argument relies on polynomial physical size only per finite fragment. It proves neither a fixed polynomial gate cap nor cofinality nor the original selector implication. A purported short-cut based on all satisfiable rows and output bits alone is refuted by the constant ones string. The main falsification tests are loss of exact witness length under key equality, hidden majority computation at a provisional gate, or a guess count exponential in n after fixing the banks. Run python3 -B verify.py --lean in atg for inherited tests. The following finite enumerator tests the agreement expansion for arbitrary pairs of shared affine predictors of two three-bit majorities. It prints 16384. The preprint theorem and the model argument are analytical.

```python
from itertools import product
count=0
for a,b in product(range(128),repeat=2):
    success=0
    fourier=[0]*4
    for x in range(64):
        u=((a&(x+64)).bit_count()%2)^int((x&7).bit_count()>=2)
        v=((b&(x+64)).bit_count()%2)^int((x>>3).bit_count()>=2)
        success+=int(not (u or v))
        fourier[0]+=1
        fourier[1]+=(-1)**u
        fourier[2]+=(-1)**v
        fourier[3]+=(-1)**(u^v)
    assert 4*success==sum(fourier)
    count+=1
print(count)
```
