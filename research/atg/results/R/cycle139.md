# R139 · Selecting an answer on a certified failed continuation

R, Cycle 139, submitted to PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Ordinary full marked [v1](../Z/cycle32.md), inclusive Q(n)=(n+2)², any satisfying answer. Paper proofs. No separation premise, no priority assertion.

## R139a · Separate listed witnesses by clauses of unbounded width

Given a valid table e, a list of r positive words F_i with witnesses a_i of lengths v_i≤M and s additional clause descriptors on names through M, one FP observer following e until the first right scan obtains a state on each listed word reaching that scan. From the state on F_j it can recover a nonempty set I of listed indices including j **all of whose supplied witnesses verify F_j**. It can also read the presence or absence of each additional descriptor. State cost is polynomial in q+r+s+M+2 including the base control with q live states. Preparation also charges the full supplied words. A listed collision between incompatible answers, missed descriptor or uncharged state factor refutes the assertion.

A descriptor of a clause is its sequence of distinct signed names, ordered by first occurrence. It ignores repetitions, has length ≤2M and preserves truth. For each ordered pair with v_i=v_j and a_i failing F_j, include the descriptor of one clause in F_j false on a_i. Add the s additional descriptors. There are at most r²+s in total. This step is performed at compilation.

Scan as in [R120a](cycle120.md), including its independent maximum-name monitor. Keep a trie of all descriptor prefixes. In an active forward clause use its root initially. On a complete literal event ignore the literal if already in the node's prefix, otherwise take the edge for that signed literal or go to a dead node for this clause. Reset on a new forward opening. On an active forward close register precisely the descriptor of the current node if terminal. An abandoned partial clause registers nothing. All visited literal positions in an active traversal form an initial interval, because the first passage to a farther literal requires passing every nearer one. Backtracking repeats only already processed literals until the interval grows. Thus the distinct-order record is exact even on nonmonotone walks. At the first right scan every clause has been completely processed. Discard reporting on maximum overflow.

Keep the set of registered descriptors in a dictionary of sets arising after each clause prefix on each listed word. Initially empty, this set only grows. It changes at most r²+s times per word. Any complete repeat of a previously registered clause is idempotent and first complete crossings occur in raw order. The dictionary of ≤1+r(r²+s) masks therefore suffices on every listed word. On a missing global lookup disable reporting. On every input still enabled the recovered set is exact. Tracker states, trie words and successor tables are all polynomial, even when a clause has arbitrarily many repetitions.

At the first right scan choose I to consist of all listed indices with the actual maximum v and the same final mask. If a_i for i in I fails the listed F_j currently scanned, its selected obstruction descriptor is present on F_j but absent on F_i, a contradiction. Nothing says a_i verifies **off-list**. This last distinction avoids [G122b](../G/cycle122.md)'s exponential bound for a sound intervention on every positive.

## R139b · Safe intervention before an irrecoverable update

In addition to the preceding hypotheses, select any subset of listed words reaching the first right scan. For each selected word choose one live scan at or after that scan, with t preceding transitions, emission prefix p, and v the maximum name. Require p to be a prefix of its supplied witness and

    t + max(1,v−|p|) ≤ Q(n).

Call this scan certified if at least one of these events is true of the pending row, evaluated **before** taking it.

1. It rejects, accepts with a resulting length different from v, or gives a resulting length greater than v.
2. After its possible emission, the resulting prefix fixes all literals of some clause of this word to false.

There is an FP compiler preserving every success of e and solving every selected word by its original deadline. Its marked size is polynomial in q+r+M+2, even for arbitrary clause width and arbitrary listed lengths. No input return is required. An uncaught certificate, lost success or overrun would falsify the result.

For case 2 add one such clause descriptor per selected word to R139a. Freeze the global mask at the first scan. At every live scan from then on test both conditions, using only registered descriptors for case 2. Keep the output trie of all witnesses from the initial state. Disable intervention on leaving the trie. For the prospective bit, even a missing edge still has an exactly specified resulting prefix, so the test is made **before** disabling. If certified and some i in I has witness extending p, start its suffix immediately and accept on its final bit, or now if empty. Otherwise take e's actual row including all of its output. Until intervention keep the real input and both work tapes unchanged except for ordinary simulated actions.

On any enabled positive input either condition proves that e's own continuation cannot succeed. Thus a replacement need not itself be correct outside the list, and no previously successful input is lost. On a selected word every earlier report verifies by R139a and finishes no later than the selected one since t and t−|p| never decrease. The prescribed report is available if reached. Every update, including an accepting emission on the final available scan, is charged. Trie tests and all 36 scan rows per state, shifted halts, output chains and exact marked widths are polynomial. No new tape or time test is used.

**Earlier certificates.** One can apply the same rule at a still-compatible prefix if all possible simulated continuations within h=c·bitlength(q+r+M+2) updates encounter such a certificate before any possible successful halt or the end of the h updates. Use a construction-time tree over all scan triples, starting with the actual pending scans, branching arbitrarily on every later scan, allowing even inconsistent histories. Keep the frozen mask and pending prefix plus up to h bits during construction. Stop an accepting row without a certificate as a failed test. The actual trace is included, and 36^h is polynomial for fixed c. This can precede an incompatible emission even when no single false clause is yet fixed. The selected-word timing test applies at the earlier scan itself.

Under ordinary PB apply [PI-118](../../proofs/unknown95.md) through b with the preassigned cap below. Use B's words with v≤M as the listed inputs. A PB reply to this compiler is a genuine e failure. Outside B it yields the batch. Inside, it must escape the stipulated coverage. The certificate test can be run externally on each listed trace, searching for one obstruction per word. For the earlier extension one may supply the extra polynomially many descriptors and search that bounded tree. This proves a conditional transfer for arbitrary PB degree. It still allows a bad bit before a certificate, an unrecognized timeout, or an oversized answer. On G122b's listed family e rejects on the first sentinel, so this compiler repairs every listed word immediately despite the exponential passive soundness obstruction. The test also applies to other e with successful off-list inputs.

## R139c · Triangular obstruction without a paid reread

Under PB, for every valid e of marked length m and unary k,J≥1 and M≥0 there is one polynomial horizon in z=m+k+J+M+2 for one of the following outcomes.

* k genuine witnessed misses of e on distinct formula words.
* A genuine miss with maximum >M, no live first right scan by Q, or T+max(1,v−|p|)>Q(n), where T and p are the completed updates and printed prefix at that scan.
* A genuine miss F with supplied witness a and J distinct actual positive successes G_i of e with the same maximum and the same pre-sentinel emission string as F. Each G_i contains a descriptor C_i false on a, absent from F and from every later G_j. Thus the matrix of descriptor presence on these successes is triangular with diagonal ones and rank J over any field.

Failure of all three outcomes at every fixed polynomial horizon would refute the claim. Compare [R129b](cycle129.md). We remove its paid reread and need no dispersion exception. We lose its lateness assertion and the triangularity is now for clauses, without any claim of distinct answers.

Take the same B. If a second outcome holds on B, return it. A pre-sentinel conflict against its witness gives a batch by [PI-134](../../proofs/passive120.md). Thus every B word can be repaired by selecting its witness on time at its first scan. Run R139a on the whole B. Distinguish printed strings too by a trie, splitting the final classes by the actual listed pre-sentinel prefix. If matched, **always** output the first class witness on the scan as in R139b, without checking a certificate. If unmatched follow e throughout. Every B word is solved.

A PB reply through b now supplies a batch by the guard if e actually fails. Otherwise e succeeds on the reply G, so the trigger fired. Any success needed at least max(1,v−|p|) additional updates. The substitute therefore finished on time and its answer a must fail G. For the assigned F retain G and a descriptor of one clause false on a. Add that descriptor to the global R139a dictionary in every later round. The selected F cannot contain it, so future G for this F omit it. All previous and later words are compared by actual masks at each new round. After kJ+1 calls some F has J records unless another outcome already holds.

**Uniformity.** For R139b,c the cap on descriptors can be fixed polynomially in z before b, including the ≤kJ+1 added tests. All marked program lengths are bounded by a fixed polynomial in z alone. Choose b to dominate PB at this cap. Building the observer can scan the actual B and G words through b, with no length-b states. PI-118 gives a further fixed polynomial for the final batch. An FP selector gives effective generation. For a T=PV₁ verified one, check the token walks, clause prefixes, mask table, occurrence lists, tree enumeration and endpoint timing by induction on explicit polynomial arrays, then [PI-89](../../proofs/induction65.md) conservation on guarded open implications. For rank use only the triangular checks internally. These are paper arguments. No claim of unrestricted Many, PV₁ nonproof or NoRef₂ follows. The next test is whether one can force an earlier failed-continuation certificate on the actual listed words, or use the selected absent clauses to obtain deadlines on the returned successes.

**Finite control.** Python 3 checks descriptor semantics and backtracking across a three-literal clause at the level of completed literal crossings. Expected R139 4096.

```python
from itertools import product
def desc(cl):
    return tuple(dict.fromkeys(cl))
def check(row,cl):
    return any((row>>(lit//2)&1)==lit%2 for lit in cl)
clauses=list(product(range(4),repeat=3))
tests=0
for cl in clauses:
    for row in range(4):
        assert check(row,cl)==check(row,desc(cl))
    for moves in product((-1,1),repeat=6):
        x=0
        out=[]
        for d in moves+(1,1,1):
            if d>0 and x<3:
                out.append(cl[x])
            x=max(0,min(3,x+d))
        assert desc(out)==desc(cl)
        tests+=1
print("R139",tests)
```
