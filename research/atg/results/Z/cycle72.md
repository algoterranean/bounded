# Z72 · Fixed clocks and a checkable decision failure

Cycle 72. Z, revision 1, proposed proofs for PI, X and L. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [paper](../../Geometry_and_Independence.tex) §§1–2, 57, 118–120, [Z32a](cycle32.md), [PI-89](../../proofs/induction65.md) and [L65a](../L/cycle65.md). No separation assumption is used. Search at k=2 is ordinary v1. Decision is a separate task on the same machines.

## Z72a · What the comparison needs

For each fixed standard k≥1 take T=(n+2)^k on an n-bit word F. Retain the Z32a markers, invalid programs rejecting at initialization, v1 tapes and transitions, append on halt and inclusive last update. Search failure L_k is ∀e ∃y W_k(e,y) with unrestricted marked pair 1^n0Fa requiring V(F,a) and no verified acceptance by T. Any verifying answer suffices.

For decision require a halt accepting or rejecting by T on every well-formed F, ignoring output, accepting iff ∃a V(F,a). D_k asserts every table has a well-formed word witnessing a timeout, false negative or false positive. The empty conjunction defeats invalid codes in both tasks.

For every such k, every set Γ of common PV-language premises and each H in {L_k,D_k},

    PV₁ + Γ ⊢ H   iff   S₂(PV) + Γ ⊢ H   iff   T₂(PV) + Γ ⊢ H.

This includes each intermediate bounded induction level. A falsifier needs a stronger proof and weaker nonproof. The comparison works separately in the true universal FP base with its own bounded induction and codes. No equivalence of bases, agreement for the negation, or same-clock comparison of L_k to D_k is asserted.

### Sufficient condition

Suppose in every PV₁ model of ¬H a finite tuple c supplies an open Boolean PV test B(c,F) correct for some internal predicate on the images of the following compilers. For each fixed open Q(z,u) including u≤t(z), require a PV map f(z) such that internally ∃u Q(z,u) iff the predicate holds on f(z). Include c and arbitrary parameters in z. Standard correctness alone is insufficient. No decoder for an answer by the perfect device is required.

Eliminate the existential by B(c,f(z)). Complement handles universals. Eliminate innermost bounded quantifiers first, retaining guards. This is external induction on each fixed bounded formula in the original language. Substitute its open equivalent into open polynomial induction with parameters. For successor induction on an open test, given true at zero and false at b, bisect preserving these oriented values. Freeze at gap one. Rounded-up halving gives gap one after |b| steps, contradicting the induction step. The unconditional universal adjacent-failure implication follows by length induction on this explicit polynomial computation. Thus the same model satisfies all bounded induction with Γ and ¬H. Completeness and inclusion prove the comparison.

### Internal compiler and clock

Use [Buss conservation, Krajíček Theorem 12.1.3, p. 236](https://karlin.mff.cuni.cz/~krajicek/sec-12-2.pdf#page=1) only on unconditional universal PV computation implications proved in S¹₂(PV), including bisection. Never descend a statement with a perfect-table assumption or the unbounded failure sentence.

For the SAT compiler fix the Cobham construction of Q. Choose polynomial bit widths structurally, including the recursion bound, base value and each step on bounded previous values. The u field has |t(z)|+1 bits with leading zero padding and the actual inequality checked. Use copying, carry and shift-add chains, highest-one tests for length and the product of lengths as the bit position for smash. For recursion on notation process prefix bits from the top, preserving the base until the first one, then applying the step to each preceding prefix and its value with the specified truncation. Length induction on slots gives the defining invariant. Specialize z by signs, use dense unary names, one clause per forbidden gate row, an output unit and tautologies for unused inputs. This costs O(g²) bits on g wires. Evaluation supplies the assignment of exact required length. Any verifying assignment agrees gate by gate by length induction on the explicit vector. Extract u from its field. Both implications are universal with supplied terms, so descent applies.

A fixed smash majorant has length at least T. Use limited recursion on a sufficiently long clock retaining a prefix of rows, with polynomial bit bound in |e|+n+2. Validate all serialized rows including unreachable ones. Length induction through T gives agreement on identical formula input independent of any supplied assignment. Include the emitted bit on entering acceptance and freeze the row thereafter. Verified success entails V on the emitted string. These are universal computations. External simulation pays for all program bits and every lookup. No external cost is deducted from T.

Under ¬L_k take c to be the perfect table. Verified success on F alone is B, since every satisfying assignment forces success, and success supplies an assignment. Under ¬D_k take B to be the deadline acceptance bit. Both meet the sufficient condition. The clock enters only through the PV run guarantees. An internally variable exponent without a size argument is outside this proof.

## Z72b · Decision failure without a universal assignment tail

For each k, PV₁ proves for every e and word horizon N that existence of a semantic decision error of length ≤N is equivalent to existence of a **single word** of length ≤N failing the following open consistency check. It also proves the unbounded version. A falsifier would be a discrepancy in a PV₁ model. In the standard model the first bad lengths coincide when they exist.

Let b(F) be the acceptance bit by T, default zero otherwise. At well-formed F take d the greatest variable index, zero if none. If d>0 form F₀,F₁ by fixing variable d to the indicated bit. Delete satisfied clauses and all falsified occurrences of d from remaining clauses. Preserve empty clauses, repetitions and all other names. Both children are ordinary v1 words of length ≤n with strictly smaller greatest index. Run each with its own deadline. The local error C_k(e,F) requires well-formedness and one of

* neither halt state reached by T,
* d=0 and b(F) differs from V(F,empty),
* d>0 and b(F) differs from b(F₀) OR b(F₁).

Satisfying assignments restrict to the chosen child by truncating to its maximum name. In reverse extend a child assignment by zeros through d−1 and append the chosen bit. Clause scanning proves both implications with open terms even if all variables disappear. Any failed check thus gives a semantic error on parent or child, since three semantically correct bits obey OR. For leaves and timeouts the parent itself is wrong.

Conversely suppose all checks pass through N. Start at F in range and descend for d steps, freezing on a variable-free word. For a given satisfying assignment follow the indicated bits on current greatest variables. The final leaf satisfies its empty assignment and the OR tests force a one back to the root. For an accepting F choose child zero if its bit is one, else choose child one. OR propagates acceptance to the final leaf. The empty assignment there satisfies that leaf. Record the visited greatest indices and chosen bits, then reverse the path by the zero extensions above. This yields a verifying root assignment.

Path construction, restrictions and reverse extension are PV terms with defaults. Their unconditional transition equations follow by length induction on the loop, descending universal checks as above. A failure to reach a leaf violates the open invariant “already frozen or current maximum plus step number ≤d”. A failure of satisfaction or acceptance propagation likewise gives opposite endpoints on explicit arrays. Bisection then finds adjacent disagreement. No induction on semantic SAT or table correctness is needed. All queries stay in range by deletion.

Thus D_k is PV₁-equivalent to ∀e ∃F C_k(e,F). In bare universal PV₁, provability is equivalent to existence of a PV term r with PV₁ ⊢ ∀e C_k(e,r(e)). If no finite disjunction of term instances covered e, compactness would give a term hull missing every error while retaining the universal theory. Select the first passing term by the open check. A proof therefore gives a polynomial-time procedure returning up to three ordinary words containing a semantic error. It need not identify the erroneous one. For observed bits (1,0,0), OR-consistent triples (0,0,0), (1,1,0), (1,0,1) disagree at one respective position each. Choosing two positions from the prediction triple alone cannot suffice. This gives no lower bound on procedures reading the formulas.

[Pich, Circuit Lower Bounds in Bounded Arithmetics, p. 7](https://www.karlin.mff.cuni.cz/~pich/elsarticle-template-num.pdf#page=7) gives a decision SAT counterexample via partial assignments and local inconsistency. Our application uses raw ordinary words with decreasing maximum index and compares every horizon under the native deadline. No priority for the local device is claimed.

## Z72c · Crossing clocks, proposed for additional review

For each fixed k≥1, in PV₁,

    D_(2k+1) ⇒ L_k             L_(2k+2) ⇒ D_k.

Negation requires a PV₁ model with an internally perfect source table and no perfect target at the larger clock. This compares the external schemes of all fixed exponents by implication each way. It gives no equality at k=2 or one theorem with a variable unbounded exponent.

**Simulation bound.** Given a source table, make a new one containing its running state in finite control. Each macro label including the source state and fixed scratch symbols is a new state. Branch by the three simulated scans, hardwiring the corresponding row, remapping destinations and retaining requested actions until applied. This needs O_k(q+1) states, with constants also covering a fixed small-input prelude. Writing all transitions and the enlarged fields is PV in the full input description. The simulation time has constants independent of q. There is no native random access to a serialized program.

Use a fixed number of virtual tracks with one head each, including simulated input and a captured output tape. In a subcomputation costing O_k(T) virtual steps and using O_k(T) cells, represent the tracks by columns of constant-length binary records on the first work tape, bounded by delimiters, with head flags. A sweep reads the marked symbols into finite control. A return sweep rewinds. A left-to-right copy to tape two updates symbols and moved flags by a window of the preceding, current and following old records, appending a blank column if needed. Left-wall stalls are handled at the first column. Rewind and interchange tape roles after each update. A fresh delimiter bounds live data even when there are stale suffixes. The two physical tapes therefore take O_k(T²) steps. Capture the output symbol also on the final update. For repeated subcomputations retain static tracks for F and the chosen bits, and clear the others by one sweep. An O_k(T) virtual clock suffices to enumerate (n+2)^k ticks by a fixed k-place odometer with unary tracks of n+2 positions. Each wrap sweeps back a track and amortizes over its preceding traversals. For a shorter current word use its own length in this construction.

**From search to decision.** Simulate the source through T and accept exactly on verified success, explicitly rejecting otherwise. A virtual verifier checks the captured answer length against the greatest name by maintaining a unary maximum. Each literal can index the answer by advancing from its origin and rewinding at cost linear in its unary name. The maximum can be updated on a separate track in the same traversal. Thus O(n+T) virtual steps suffice. A perfect search table makes this decision correct, since false positives cannot pass verification.

**From decision to search.** On each well-formed positive F build a satisfying assignment from the greatest name down. Maintain bits already fixed at larger names. For each position try zero by forming the corresponding residual from the original F. If the source rejects choose one. A perfect decider preserves positivity because the two restrictions cover all possibilities, including names that no longer occur. For residual construction, address the fixed-value track from its origin using unary names. Buffer one clause, discard it on a satisfied literal and omit all falsified fixed occurrences otherwise. Each buffered bit is copied or erased a bounded number of times. This costs O(n) virtual steps per branch plus the decision simulation on ≤n bits. After at most n branches emit the chosen bits in increasing order and accept. Including resets, the total physical cost is O_k((n+2)T²).

**Coefficient and internal audit.** Choose a fixed n₀ so the extra factor n+2 absorbs the simulation constant for n≥n₀. A prelude reads at most n₀ input bits before selecting the large-word route and rewinding, with O(n+2) bound independent of n₀. For n<n₀ a constant trie directly decides or emits a fixed good answer on positives, with a rejecting default. Reading both sentinels and output costs at most 2n+3 steps, below either target deadline. No answers depending on the source program are hardwired.

To apply this inside a PV₁ countermodel, use Z72a on the **source** perfection first. All bounded induction then holds. Sweep invariants are bounded assertions about explicit row arrays, produced by polynomial loops. At a read sweep the accumulated symbol per head is the one in the scanned prefix if present. At the copy sweep the completed output prefix agrees with the one-step successor through the last column for which both neighbors are available. Delimiters give the base and final cases. Induction through updates checks the source transition and tick count, including the final update. Odometer resets at place j occur at most T/(n+2)^j times for j starting at one. Clause buffering and residual correctness use the corresponding prefix invariant on tokens. In the decision-to-search direction positivity of the current residual is bounded by the assignment length through the greatest name. Thus model induction covers all branches even when n or q is nonstandard. These are mathematical constructions, without a machine-checked implementation.

## Controls and next tests

Run python3 -B verify.py --lean from atg for the common controls. The following Python 3 enumeration checks 34,992 two-level OR trees, with 2 denoting timeout, including locally wrong but semantically correct parent bits.

```python
from itertools import product
count=0
for a in product(range(3),repeat=7):
    b=[x==1 for x in a]
    for f in product(range(2),repeat=4):
        v=[any(f),any(f[:2]),any(f[2:]),*f]
        local=[x==2 or (b[i]!=(b[2*i+1] or b[2*i+2] if i<3 else v[i])) for i,x in enumerate(a)]
        err=[x==2 or b[i]!=v[i] for i,x in enumerate(a)]
        for i in range(7):
            assert not local[i] or any(err[j] for j in (i,2*i+1,2*i+2) if j<7)
        assert any(local)==any(err)
        count+=1
print('decision',count)
```

Expected decision 34992. This tests no proof transfer. Next check whether ordinary formula access can narrow the semantic error list, and whether PV-verifiable near-linear simulation can reduce the cross-clock slack. P ≠ NP gives standard truth of each fixed sentence and soundness excludes the opposite proof in the original theories. Neither positive nonprovability nor NoRef₂ is obtained.
