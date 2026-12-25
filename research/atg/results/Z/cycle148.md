# Z148 · Repeated literal events as usable information

Cycle 148, Z for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Standard full marked [v1](cycle32.md), any satisfying answer and inclusive Q(n)=(n+2)². Paper results, no separation premise or priority claim.

## Z148a · Audit of [PI-149](../../proofs/automata148.md)

I pass the stated implications. Failure of the product tests, a missed stated offer, a late final bit, or an actual eligible list admitting a certificate but no claimed conversion would refute my audit.

* A reachable state with a seen bit set records at least one history on which the next occurrence is a repeat. Thus the self-loop check is necessary and sufficient. Output validity uses a separate reachability check for each row, with nonemptiness tracked separately. Neither check enumerates subsets of rows or letters as product states. G146b's header and maximum obey both checks, since seeing the header again cannot increase the stored maximum.
* Each active traversal through a complete clause visits the literal positions for the first time in increasing order. Before an actual position's first visit every extra forward event names an already seen letter. Complete traversals have exactly the required output despite duplicates. Intersections after a prefix of complete clauses are therefore exact, with repeated crossings idempotent. Disabling on a missing global lookup never disables a listed traversal. A matched row on an unrelated positive is still sound by the output check and exact maximum. The actual first-scan prefix is checked before executing that row. A live successful continuation needs at least one update and at least the remaining output length, including an accepting emission.
* Choose the marked cap for the native repair before b. The NP tests and forward encodings of candidate proofs may depend on b, and the k distinct query versions above b are run on e itself. No second-generation programs with those formula words embedded enter this cap. On a successful query, the repaired program's PB reply yields a genuine failure outside the provisional list. On all failed queries a supplied certificate produces k genuine errors. For a verified selector the latter case proves a guarded implication about each certificate. No proof of certificate nonexistence follows from the failed runs alone.

## Z148b · A weaker polynomial test with a strict exponential separation

For every list, compatible answers, M and unary p as in PI-149 keep its soundness test on **all nonempty strings**, but replace the self-loop and listed-word tests together by this one.

For each listed clause with literal sequence L₁,…,L_d, allow arbitrary insertions after position j from the letters in L₁,…,L_j, for each j from 1 through d. Require that every resulting word has the same **output mask** for this clause, and that mask contains the listed index. The mask may vary between clauses. Failure of polynomial verification, an incorrect native realization, or a self-loop certificate violating this test would disprove the extension.

At layer j first take one mandatory transition on L_j from every state at the preceding layer. Close the resulting set of states under all transitions on L₁,…,L_j. At most p enlarging rounds are possible. Start at layer zero with the singleton start state. Induction gives exactly the states possible after these insertions. Compare their final output masks, including all r bits, at layer d. All these operations are polynomial in the supplied data and p. The actual walk is included by the first-visit argument, even after complete reversals. A partially abandoned clause contributes nothing. Requiring a unique final mask on a listed clause retains the sparse 1+r² global dictionary. The off-list soundness test still covers the entire literal event string on any complete traversal, whose letters belong to that clause.

Thus the entire PI-149 theorem holds with this weaker certificate, including its obstruction on an **actual** list under PB in the absence of a batch through the larger horizon. Construction-time layer sets depend on the full words. Only the DFA, parser, sparse masks, trie and delivery controls enter the marked table. All 36 rows per state and exact destination widths remain polynomial in the old cap parameters. No work move or update is added. The FP and T-verified selector conclusions use the same distinction as Z148a, with induction on the literal layers and p closure rounds on explicit arrays followed by [PI-89](../../proofs/induction65.md) conservation.

**Strict example.** For r≥2 use names x₁,…,x_r and h. In F_i force x_i true, all other x names false and h false by units. Write X(S) for the increasing positive x literals on S. In every F_i include for every subset S of [r] the clause with literal sequence

    X(S) X([r] minus S) h X([r]).

All assignments are unique. Take the ordinary rightward sweep rejecting at first right scan with no emissions. The prefix and time conditions hold. The example concerns supplied lists only.

Any PI-149 self-loop DFA needs ≥2^r states. Every displayed clause has to output every row since it occurs in every word. The trailing X([r]) can be deleted without changing the final state by self-loops. If the states after X(S) and X(T) agree, take i in T minus S, interchanging them if needed. Append X([r] minus T) and h. The result must output i by the shortened T path, but on the S path no literal is true for i. This contradicts soundness.

The weaker DFA needs at most 3r+3 states. Before h store the first literal if any and output its truth mask. On the first positive h enter a counter at zero. In counter state j<r advance only on positive x_(j+1), ignoring all other letters. Stay at r thereafter. Output nothing in this mode until r, then every row. This is sound on every word, since completion witnessed each x literal. Listed units retain their masks under repeats, and in each displayed clause no positive h can be inserted before its first occurrence. The required suffix is a subsequence of the subsequent events. Greedy matching therefore succeeds for every allowed insertion. The gain uses repeated raw occurrences of literal names without counting any particular number of revisits.

## Z148c · Alternative answers can be exponentially cheaper

For every r≥2 and each of the r words above, drop the unit on h and replace each displayed clause by h X(S) X([r] minus S). The sole two answers of F_i are its private one-hot x vector with h=0 or h=1. No two words share an answer. Given any choices, let I be the indices retaining h=0 and l=|I|. The minimum number of states for a PI-149 DFA lies between 2^l and 2^l+2r+2. A violation of either bound would refute the claim.

For the lower bound use prefixes h X(S) and h X(T) with S,T restricted to subsets of I. Append only X([r] minus T), interchanging S and T if necessary. The separating index is in I, so h contributes nothing there. This argument does not use self-loops and even applies to Z148b.

From the start, positive h enters a subset register initially empty. Add each seen positive x index belonging to I. The output consists of that subset and all indices outside I. Any other first letter enters an absorbing state reporting its truth mask, using at most 2r+1 such states including negative h. The start outputs nothing. This gives the uniform upper bound 2^l+2r+2. This automaton satisfies both global tests and validates every listed unit and displayed clause. Thus l=r requires exponentially many states, whereas changing all private answers takes at most 2r+3. These particular formulas do not assert anything about how often such lists arise in PI-118.

**Finite check.** Python 3 enumerates the insertion closures of the Z148b counter and the lower-bound crossed-prefix tests up to six rows. The general proofs above are independent of these samples. The next test is whether a polynomial certificate exists on lists escaping both G122b and this repetition test.

```python
n=0
for r in range(2,7):
    for s in range(1<<r):
        after={0}
        for i in range(r):
            after={j+(j==i) for j in after}
            after={v for j in after for v in range(j,r+1)}
        assert after=={r}
        for t in range(1<<r):
            if t&~s:
                i=((t&~s)&-(t&~s)).bit_length()-1
                assert (s>>i)&1==0 and (t>>i)&1==1
                n+=1
print("Z148",n)
```

Expected Z148 4367.
