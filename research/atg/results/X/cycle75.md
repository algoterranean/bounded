# X75 · Full-vector review and a batch tradeoff

X, Cycle 75. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [paper](../../Geometry_and_Independence.tex), [G74](../G/cycle74.md), [PI-83](../../proofs/collection61.md), [G62](../G/cycle62.md), [A57b](../A/cycle57.md), [PI-69](../../proofs/parity53.md), [PI-77](../../proofs/correction56.md) and [L71](../L/cycle71.md). No complexity separation. G74 uses ordinary n-bit words and ordered decision circuits. The final clock audit concerns native tables instead.

## X75a · Independent audit of G74a,b

I pass G74 with one explicit bookkeeping detail. A stage payload includes the *current* query's correct decision, which need not be shallow on the preceding history. Fix the entire vector of these decision bits before applying the product bound and sum afterwards. This costs at most 2^J for J fixed stages. The decision bits are constants only for the upper estimate. In the actual construction every installed answer is computed from the true request. Alternatively include the current canonical SAT response test when charging a target product. Guesses for the current witnesses cannot be charged by a plain union bound at u=ceil(√n).

More precisely, for each fixed fragment and prescribed patches the upper loss in G74a is bounded by

    O_J(n b_J/√K + (1+t_*+Σ_i t_i)log(n+2) + J)

with the indicated thresholds. A falsifier must violate this estimate at arbitrarily large sizes with fixed resources. The following proof includes the case of multiple simultaneous queries in X75b. For one query at a time use T=1 below.

**Conditioning.** The physical slot has Θ(nT) trit payload coordinates. Repeat each column of [I | A] K times. A is the constant-distance tensor check matrix of G62a. Fix all check digits only in the upper count. A systematic sum is then the corresponding target minus a constant. Every enabled decoder wire reads a single systematic block or is constant. On disabled paths mask before arithmetic. Exposed raw constants can still be read. Balanced AND/OR trees comparing all bits, including all their internal wires, are shallow externally. A prefix AND testing priority is a single conjunction of negated preceding matches. Slot-level enables have fixed nesting depth. Thus stage i targets can depend nontrivially on complete **earlier** decoder vectors, but after expansion need only shallow gates over raw data and single-block functions on those earlier stages. A varying enable is implemented by shallow selection between the two cases. No assertion is made about arbitrary functions of an entire slot.

**Histories.** For a request fixed by a true preceding prefix, encode a witness by present small names and the regular grid through long unary runs as in G67a, using zero gaps. The maximum name and inactive fields are fixed, so a certificate identifies exactly one response. For each word, choose its canonical certificate using the first singleton zero bucket of an ordered affine list, or a fixed default on emptiness. For K' candidates an affine map at output width ceil(log₂(2K')) isolates any specified candidate with probability ≥1/(8K') by pairwise independence, hence isolates some candidate with probability ≥1/8. A polynomial list per output width suffices by union over all words. Fix the list before the approximation coins. This choice is external and supplies actual individual witnesses, with no new symbols in old comprehension schemes.

At each fixed true prefix, amplify candidate verification for all 2^s certificates of s=O(√n log n) bits by O(s+log n) independent copies and exact majority. The degree is O((s+1)polylog n). Given the correct candidate vector, each bucket needs just OR over members and OR over pairs to detect uniqueness. Random linear tests for OR use O(log n) forms for inverse-polynomial error regardless of fan-in. Compute the first singleton index with shallow priority. Check a proposed response by the same index and a single member bit, or the default. This works simultaneously on every proposed continuation because the estimated vector and index at a prefix are shared. A guessed auxiliary circuit evaluation vector of length S admits a shallow validity check amplified to error below 2^(−S) times an inverse polynomial. Its uniqueness includes a fixed default for bad input. A different transcript first diverges at a true prefix, where it is excluded. Off-path accuracy is immaterial. Repeated requests have the same canonical answer.

There are polynomially many actual invocations at an input. For a fixed number of stages with T simultaneous queries per stage the degree D for checking a whole transcript is at most (T√n+S+1)log^C n. Each product of t target coordinates has degree D+td, d=polylog n, by summing the common transcript check times the product of the t target approximants over guessed prior histories. The only extra inputs are earlier single-block functions and raw bits. Truth on all actual coordinates on at least half the successful points follows by pointwise probability and averaging. The exponential arrays and sum are used for dimension counting only. No such gates are put in the device.

**Reduction.** Trit characters form a basis over F₄ by orthogonality. For odd width 2p+1, the monomials on at most p variables, with and without a majority factor, give a basis by triangular evaluation on the lower half of the cube and complementation on the upper half. Compare [Chattopadhyay et al., Definition 2](https://arxiv.org/pdf/2609.28839v2#page=11). Tensor these bases. In G74's score a raw trit edit changes the modal deficit by at most two. The binary block bracket at degree p is B. Reexpansion can remain high, with no pivot change, or lose B on returning low. Going from the last low degree to high changes the bracket by 2−B. Thus a possible pivot bonus change of B/2 keeps every raw edit cost ≤2. Multiplication by a nonpivot majority leaves all monomial supports unchanged.

Removing t_i saturated trit frequencies by modal shifts costs at most (D+t_i d)b_(i−1) in reintroduced score, against a drop t_i b_i. Removing t_* pivot majorities together costs at most (D+t_*d)b_J, against a drop t_*B/2. In the latter expansion multiply nonpivot majorities first. With the ceilings of G74a and d b_(i−1)/b_i, d b_J/B tending to zero, both inequalities are strict on every summand. Scores can be negative but the basis is finite. Induction therefore leaves fewer than the prescribed exceptional counts. The trit near-tie fraction is bounded by 1/3+O((b_i+1)/√K) via binomial conditioning on any pair of symbol counts. The binary no-pivot fraction is superpolynomially small since B is of order √ℓ/log n and each bank has ceil(log₂ n) independent blocks. Unexceptional binary factors cost at most 1/2 plus this small error. Choosing exceptional blocks and allowing their factors freely costs O((1+t_*+Σ_i t_i)log n) bits. For T=1 this proves the stated bound, including the extra decision guesses, after averaging the check digits. With K=n^(1+η) rounded up and b_i as in G74a all three error exponents are strictly below 1/2. With K=ceil(n√H), b_i=ceil(H^(i/(32(J+1)))), the D needed is specifically ≤√n H^o(1) if S≤√n H^o(1). An arbitrary n^(1/2+o(1)) bound on D would not suffice for very slowly growing H. Using the actual degree resolves this point.

## X75b · Simultaneous full evaluations and the tradeoff near n²

**Proposed strengthening for review.** Let g be a certified gate budget, n^(1+ε)≤g≤n^(5/2) for a fixed ε>0. Let 1≤T≤u≤m≤n. Define

    A = g u²/(n³ T³).

Assume A grows faster than every fixed power of log n and T√n/u ≤ A^o(1), meaning at most A^δ eventually for every δ>0. Use the dimension conventions of PI-83 along an unbounded admissible sequence. At one n above all standard numerals, a model as in G74b can have simultaneously

* a correct total represented SAT device of size ≤g on n-bit words,
* full joint evaluations of that device and verifying assignments on positives for every represented batch of at most T n-bit words,
* evaluations of all ordered circuits through u gates and u inputs,
* one m-row list with no represented submission of u chosen distinct correct decisions.

The increasing r=o(u) error version holds too. A falsifier would force the submission in every model having the three grants, or find a failed finite estimate. Standard finite concatenation supplies the opposite polarity at any fixed standard floor. Thus the corresponding implication is independent over the stated true shallow parity base and V⁰(2) reduct. This is a separate, stronger antecedent than the original Point hypothesis.

For example, at **exactly the n² gate cap** take u≈√n W with W growing faster than all log powers and u≤n, and T=floor(W^α) for any fixed 0≤α<2/3. Indeed A≈W^(2−3α). For u=ceil(√n) and g=n²H with H as in G74b, any T=H^o(1) is allowed. At g=n² and u=ceil(√n) the hypotheses fail even with T=1.

**A stage for a batch.** Pad to T entries including inactive markers. Use one fresh physical stage with L=Θ(nT) payload trits for the entire batch. Decode the stage once when enabled, comparing every stored active word to the current input in parallel. Stop at the first matching stage. Inside the stage select the first matching entry by parallel prefix conjunctions of failure flags, built by bounded fan-in trees. All these intermediate wires are still shallow externally. Even O(T²) physical priority gates fit O(nT). No enable depends on an earlier entry within that stage. Across stages mask every raw input before arithmetic whenever a previous stage matched. A repeated word gives the same decision. Its witness is the fixed choice from X75a. Provide the rectangle of all T full evaluation vectors as an external answer. On a repeated batch or a scalar request the same input has the same unique circuit vector. The cost to the physical device is one bank per ground batch invocation, including repetitions. The number J of such invocations in the finite fragment is fixed, even though T grows. The gate count of each bank, including comparison and decoding, is O_h(LK+L^(1+1/h)) for fixed large tensor order h.

Take K=ceil(√(ngT)/u) and b_i=ceil(A^(i/(32(J+1)))) with b₀=2. Then K≥n^(ε/2), LK=Θ(g/√A), and L^(1/h)≤K for sufficiently large fixed h. Hence all J stages fit. Also

    L/√K = Θ(u A^(−1/4)),
    b_J ≤ 2 A^(1/32),           D ≤ u A^o(1).

The actual D from X75a meets this bound with S=u. Since A≤g/n≤n^(3/2), the binary threshold B=n^(1/4−o(1)) dominates b_J by a polynomial factor. The trit exceptions cost at most O_J((1+D/A^(1/(32(J+1)))) log n)=o(u). The binary exceptions cost O((1+D b_J/B) log n)=o(u). The near-tie loss is O_J(L b_J/√K)=o(u). The TJ guessed current decision bits cost o(u) since T/u≤A^o(1)/√n. Thus each fixed patched event has original probability at most 3^(−Σ_i L_i) 2^(−m+o(u)), using the installed prefix of stages only.

**Conditional lower bound and replay, including G74b.** Unfreeze the check digits for the lower estimate. Let M=Θ(LK) and D₀=L log^C n for C large enough after fixing monitor resource bounds. In A57b use replacement probability 8D₀/(ρM)=o(1). The strict mass estimate uses distance ρM, the union over 3^L words and the negligible tail from Hoeffding. Its logarithmic cost is O(D₀²/M + D₀√(L/M))=O(L log^C n/√K) after adjustment of C. The first term is absorbed since K grows polynomially. For a monitor cell of mass at least exp(−L log³ n), multiply ceil(L log⁴ n) independent polynomial approximants of inverse-polynomial error. The false-hit probability divided by this cutoff is negligible even relative to 3^(−L) exp(−O(L log^C n/√K)). The degree fits D₀. The translated rank argument of PI-69 applies because distinct frequencies within distance D₀ of the strict set cannot differ by a row word. The conditional mass of every required payload is therefore at least 3^(−L) exp(−o(u)). This argument requires no γ<1 restriction.

During a fresh edit freeze the list seed and every other bank. Preserve all normalized batch requests through this edit, prior guards and protected discrepancies, and earlier auxiliary circuit inputs including their validity. Marked word arrays cost O_J(nT) bits and normalized circuit inputs O_J(u log n) bits, using binary predecessor addresses even on one-hot source formats. Given the cell, previous true witnesses and auxiliary replies are constants. Recompute all earlier device vectors on their installed prefixes, using defaults on provisional failure. Arithmetic on frozen banks is constant conditional on enable, while later banks expose raw fields but have masked arithmetic. In invocation order equality of monitor values forces the same normalized inputs and stops. Thus each cell test is a fixed shallow parity predicate in the bank being edited. Dependence on the other frozen data is permitted by nonuniformity. There are exp(O_J(L log n)) cells. Tiny cells have negligible total mass even after all likelihood costs.

On good cells resample uniformly conditioned on the entire requested payload. The density relative to the original product law increases by at most 3^L exp(o(u)) per step: for each frozen complement the mass entering a cell is at most its old density cap times its original mass, and the output spreads it uniformly over the selected subcell. No independence after earlier edits is assumed. At each discrepancy test the density factors through that prefix cancel the installed 3^(−Σ_i L_i) factor. Patch missing positions by O(m 2^(m−u)) fixed choices. For increasing r-tuples use the PI-77 quarter-Hamming margin, retaining the fixed format and aggregate all-wrong guard for one externally chosen hitting tuple. The extra guesses of earlier tuples cost O_J(r+log n)=o(u). The labels are constants inside the frozen lower monitors only. In the upper estimate they are unknown. The total abort probability is at most 2^(−(1−H₂(1/4))u+o(u)) times a fixed number of tests, hence tends to zero.

**Model step.** Include each batch evaluation and witness operation, defaults and all relevant ground instances, including accepting whenever a ground verifying pair is supplied. A scalar input is a one-entry batch. For each ground submission add a fresh discrepancy index or increasing tuple, and close under the enlarged term language through all finite stages. Include tests at every ground index into each tuple, even terms added later. For a batch call every active row matches no later than that batch's stage. Later slots cannot affect that path except via exposed raw fields. Every finite fragment can be ordered by dependency, including these row tests. On the current valid normalized words the standard circuit actually computes the required decision and its complete trace. It need not be correct on all unmentioned standard words. All acceptance directions are justified by actual canonical assignments. Each tested discrepancy is preserved by its guard and the normalized word at the introducing edit. Repeated terms with equal arguments give equal results by deterministic choice, uniqueness and masking.

Compactness gives all ground constraints. Restrict to the term hull. Old universal axioms descend and old bounded numerical guards are absolute by shallow search for the least violation, including the local gate and exact assignment checks. Each represented list has the named rectangle and each of its represented coordinates passes the checks. A represented satisfying assignment forces acceptance by the ground implications, and acceptance supplies a represented assignment. No comprehension or induction in the new reply symbols is imposed. The discrepancy requirements exclude every represented submission. The reduct retains the same domains and witnessed properties. This verifies the model step of the original G74b for T=1 and the stated batch extension. For G74b's separate regime u≥√n/H^o(1), S≤√n H^o(1), the same proof uses the actual S in D and the original K,b_i from X75a; no assumption S≤u is needed there.

## X75c · E74 review

The component result is [E74b](../E/cycle74.md), the clock comparison is E74c. Both pass under their stated restrictions.

For component probes the two directional messages are needed. A subtree with no changed leaf retains its old inside table, but can have a changed outside table. On the path from the root to such a node there is at most one passage from affected to unaffected, at which the updated sibling must be used. At a retained fork use both updated children. Everywhere else a path transfer sees only the baseline local tests and unaffected siblings. Thus a selected gate uses constantly many retained tables, with endpoints fixed before evaluation by the masks and ancestry. Each marked port or specified controller pin has enough gates for a constant reconstruction. The universal finite check applies to the actual resulting rectangle, given the supplied topological layout and linear mark bound. A dynamically chosen address outside the certified mask would fall outside the claim.

For each standard k≥1, assuming source perfection first gives bounded induction by Z72a,b. In E74c's stack simulation, changing digit 5 to 3 transfers an entire next-level segment, and changing −1 to 1 borrows one. The highest visited h changes the total occupied prefix length through h by exactly one symbol. Thus editing the old concatenation then resegmenting it on the second tape preserves order, even through a pop traversing empty levels. Each upward transfer requires at least two new incidents. Consequently at most s/2^i operations visit level i among s updates. The total cost of prefix scans is O_k((s+1)log(s+2)). The nonstandard source state is represented by the state of the compiled table, paired with a fixed number of simulator control states, so no q-dependent computation is hidden. All tape-size, carry and occupation invariants are bounded by the polynomial records available after the source upgrade. This is an explicit implementation of the classical [Hennie–Stearns §3](https://www.cs.bu.edu/faculty/gacs/courses/cs535/papers/HennieStearns66.pdf#page=3) time bound.

Search to decision takes O_k((n+2)^k log(n+2)) steps with actual verification. Reverse conversion needs at most √(2n/3) choices of occurring names by unary cost. On each residual use its own clock. The virtual verifier and restriction operations scan at most linear total unary data per residual. The resulting cost O_k((1+√n)(n+2)^k log(n+2)) is absorbed by power k+1 beyond a fixed standard threshold. A fixed small-input trie covers shorter words including the empty conjunction. Thus D_(k+1) implies L_k and L_(k+1) implies D_k in the specified presentation. A falsifier must violate the resource guarantees or supply a source-perfect model without the larger-clock transformation. Neither direction treats equal deadlines.

## Controls and limits

Run python3 -B verify.py --lean in atg. This independent Python 3 snippet checks the batch exponent identities at tenths and actual stack order after 10,240 updates. Expected output is X75 139 10240.

```python
from itertools import product
from fractions import Fraction as Q
done=0
for G in range(12,26):
    for u in range(4,11):
        for t in range(0,u+1):
            # powers in tenths, require A polynomial and t sqrt(n) <= u
            a=G+2*u-30-3*t
            if a<=0 or t+5>u:continue
            k=Q(10+G+t,2)-u
            assert 10+t+k==G-Q(a,2)
            assert 10+t-k/2==u-Q(a,4)
            assert k>=Q(G-10,2)
            done+=1
count=0
for ops in product((-1,1),repeat=10):
    stack=[0]*200
    levels=[[0]*(2<<i) for i in range(6)]
    for j,d in enumerate(ops,1):
        b=tuple(len(s)>>i for i,s in enumerate(levels))
        bs=list(b)
        for h in range(6):
            bs[h]+=d
            if 0<=bs[h]<=4:break
            bs[h]-=2*d
        old=sum(levels[:h+1],[])
        if d==1:
            old.insert(0,j)
            stack.insert(0,j)
        else:
            assert old.pop(0)==stack.pop(0)
        for i in range(h+1):
            cut=bs[i]<<i
            levels[i]=old[:cut]
            old=old[cut:]
        assert not old
        data=sum(levels,[])
        assert stack[:len(data)]==data
        count+=1
print("X75",done,count)
```

No finite control proves the asymptotic estimates. G74 and X75b remain local device implications. The exact combination of n² gates and ceil(√n) submissions is open. No transfer to a single native challenge, arbitrary circuit probes, or P ≠ NP ⇒ NoRef₂ is claimed.
