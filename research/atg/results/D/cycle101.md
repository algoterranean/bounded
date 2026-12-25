# D101 · A common horizon from an arbitrarily small logarithmic clock increment

Cycle 101, D for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), marked [v1](../Z/cycle32.md), T universal PV₁. Any verifying assignment. The conclusions about errors use the original inclusive quadratic deadline Q(n)=(n+2)². The stronger antecedents below **change the deadline** and require separate proofs. All claims are mathematical submissions.

## D101a · Delay the choice of input until first seeing the sentinel

Given valid e of marked length m, unary k≥1 and unary b≥0, put h=24+9 ceil(log₂(2k)). There is a PV construction of either a batch of k distinct Q-misses of e or 2k valid tables V_j with the following T-verifiable rules.

* A Q-miss of V_j at n≤b gives a batch of k distinct Q-misses of e.
* A Q-miss at n>b gives a positive e-input Y of length N=n+h with the j-th final tag of [A99](../A/cycle99.md). Either e misses Y or the successful run satisfies [E100b](../E/cycle100.md)'s strict inequality with this h. A miss of V_j through Q(n+h) on this branch gives an actual Q-miss of e on Y.

The codes have size polynomial in m+k+b, chosen before any replies. All conversions cost polynomial time and space in those parameters and supplied records. A failed guarded conclusion, time or size estimate falsifies the claim.

**Proof.** Apply [PI-118](../../proofs/unknown95.md)'s preprocessing directly to e. A completed list suffices. Otherwise retain its list L and failed family of k queries. Any new short miss of e outside L supplies a satisfying answer to every failed query and hence a full batch. Use the [E100b](../E/cycle100.md) short-block compiler to obtain c(e), which preserves each actual success by the same deadline, saving the indicated updates. For the actual-error conclusions alone c(e)=e suffices.

Simulate c(e) with an extra finite-state position counter accurate until the input position first reaches b+2, with the left sentinel at 0. On reaching b+2 switch permanently to long mode. **At the first right sentinel**, if still in short mode the length is ≤b and we execute c(e) there and henceforth directly. If in long mode simulate the j-tagged word by A99's virtual suffix from this transition onward. No previous transition distinguishes the two words, even for early output, reversal, or halt without seeing a sentinel. The short counter handles left-wall stalls and need never exceed b+2. A head reaching b+2 at the first right sentinel itself is already in long mode. The code overhead is O(b+h+2) per simulated state. The right wall is at n+1, so this realizes exactly the intended behavior for every length without a timing test or a startup scan.

For each such simulator test compatibility on the **already witnessed** list L. Incompatibility gives k misses of the simulator on k successively longer extensions by [D94b](cycle94.md)'s conflicting unit. To infer errors of e here apply the very same prefix argument to c(e) directly. On each listed short F its emissions through |F|+1 agree with the simulator. The unit extensions therefore all defeat c(e), which preserves successes of e. Return the k original misses. Otherwise patch L with [D94a](cycle94.md) and call the result V_j. The patch succeeds on L and retains every unlisted success by Q(n). It also retains success by Q(n+h) since the only delayed unlisted halt is released by n+2. Thus an unlisted short miss defeats e and triggers the query family. On long words the virtual simulation gives the asserted choice by the E100b bound. Long positives are nonempty, so the tag uses no additional answer bit.

Construct the counter product, run the compatibility tests and compile all tries by polynomial scans. All witnesses and query families remain polynomial by PI-118, and k extensions suffice using repetition counts 1 through k. The invariant for the counter is checked by length induction up to the supplied time, and the earlier patch, query and suffix verification arguments apply with the larger time bound polynomial as well. These open implications descend to T by [PI-89](../../proofs/induction65.md). No list of all short errors is assumed.

In particular ordinary PB (a polynomial bound on shortest Q-misses) gives k actual errors or k different E100b late successes **all above any preset unary b** in the latter case, with polynomial horizon in m+k+b. Use one miss per table. At least k of the 2k tagged words are errors or at least k are successes, unless a short branch already supplies the batch. FP selectors and T-verified selectors preserve their respective uniformity. The option of forcing late successes past polynomial b is the change from A99's explicit blacklist.

## D101b · Trade the discrepancy for a stronger antecedent

For any fixed rational ε>0 let

    Qε(n) = Q(n + floor(ε floor(log₂(n+2)))).

If PB holds for this larger deadline then [D97b](cycle97.md)'s Many holds at Q. An FP refuter for Qε gives FP generation of the Q batches. A T proof of the single-challenge sentence with Qε gives a T proof of [L99a](../L/cycle99.md)'s Batch at Q.

Indeed choose b=(m+k+2)^C with C a fixed integer ≥60/ε and ≥1. For n>b the added integer is ≥h since h≤42+9 log₂ k and m+k+2≥4. Thus every long Qε-miss transfers to an actual error, and every short one suffices by D101a. All 2k calls have a common polynomial bound. Use finite term selection for the T premise as in [Z87b](../Z/cycle87.md), checking every slot of the supplied arrays by length induction and conservation. Conversely failure of Many rules out **every** such polynomial shortest-error bound at Qε. This does not rule out PB at Q.

**Standard robust consequence.** Under failure of Many, there is a single robust set S as in [PI-90](../../proofs/intervals69.md). Eventually on S for every fixed integer A≥1 and rationals δ,ε>0, one native table of length ≤n^δ solves all positives through n^A using Qε. At stage i apply failure of PB at Q_{1/i} to obtain a table of marked length u without a miss through (u+2)^(4i³+3). We can take arbitrarily large u by the finite-exception argument of PI-90, padding any perfect table if necessary. Take disjoint intervals [(u+2)^(2i),(u+2)^(2i²)]. Their union works since eventually 1/i≤ε, 2iδ≥1 and 2Ai²≤4i³+3. This improves D97b's external repetition on the sparse intervals to one native run at a changed deadline. No efficient computation of the table is implied.

## D101c · Simultaneous model consequence

If some T-model fails Batch then there is a T-model **still failing Batch** with a single valid table perfect at Qε for every standard positive rational ε. The table also meets Q on a represented initial interval through b, with b larger than every fixed power of the original m+k+2.

Fix the original e,k witnessing failure, pass by compactness to an elementary extension with that large b, and construct D101a's tables. For each represented horizon H, some index j has no miss through length H using deadline Q up to b and Q(n+h) thereafter. Otherwise each j has a bounded miss. [L99a](../L/cycle99.md)'s internal SAT solver finds one for every j by polynomial scans on these bounded questions, yielding one internal array. More explicitly, the solver on the compiled predicate with j as input succeeds individually for all j. Mapping this fixed procedure over the unary list makes the array, and open verification checks every slot. D101a would give a prohibited tuple.

By compactness choose a common j and infinitely many represented H_i, i standard, starting beyond all supplied lengths including the chosen table and b, growing at least by squaring, with the stated absence through each H_i. Any finite part uses the largest required horizon. Take the PV-closed cut of elements whose lengths are below some H_i. Universal T and absence of the tuple survive. Every represented positive now meets the piecewise deadline, which implies every stated Qε bound since h≤42+9 log₂ k. The original parameters and b remain in the cut, as do all standard powers needed for comparison. This uses no Dec, EF proofs or unbounded collection. The choice of model matters. [L99b](../L/cycle99.md)'s hard-seed hull need not be sparse. Its common extension supplies actual misses for each old table.

**Comparison and remaining test.** The parent fixed-clock speedup note §6 concerns padding under different quantifiers. [Ben-Amram, Christensen and Simonsen, abstract](https://cjtcs.cs.uchicago.edu/articles/2012/7/contents.html) rules out general linear speedup with fixed resources, without deciding this additive problem. No priority claim. The new test is to eliminate the shift h on the late branch, or force a Qε refuter from an exact proof. Neither P ≠ NP nor an exact refuter has supplied that. No independence follows. A falsifier of D101b or D101c must meet the respective premise and violate its consequence. Run the inherited verification and A99 control. The following Python 3 check additionally tests the integer threshold and sentinel split including left moves. It cannot check the compiler theorem.

```python
for m in range(1,10):
    for k in range(1,129):
        h=24+9*(2*k-1).bit_length()
        for p,q in ((1,7),(1,1),(9,2),(101,1)):
            C=max(1,(60*q+p-1)//p)
            b=(m+k+2)**C
            assert p*((b+3).bit_length()-1)//q>=h
for b in range(12):
    for n in range(12):
        pos=0
        for x in range(n+1):
            for move in (1,-1,1):
                pos=min(b+2,pos+move) if pos<b+2 else pos
        assert (pos==b+2)==(n>b)
print("D101",9*128*4,12*12)
```

Expected D101 4608 144.
