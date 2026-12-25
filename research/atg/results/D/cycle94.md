# D94 · Avoid any supplied list on the original table

D, Cycle 94. Proposed proofs for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md) and [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Ordinary marked v1, actual input and any verifying output through the inclusive (n+2)² update. Write T for universal PV₁. Compare [PI-6](../../proofs/menus.md), [R12a](../R/cycle12.md), [D22a](cycle22.md) and [PI-35](../../proofs/boundary.md). Their short coverage and budget arguments concern specially compiled machines. Here the given program may use all its time and both work tapes on unlisted inputs. [Pich, §1](https://www2.karlin.mff.cuni.cz/~pich/clbaapal.pdf#page=1) supplies error-witnessing context for circuits. No external construction of a table is invoked.

## D94a · Synchronous insertion

Take any valid program e with q states and any finite dictionary of distinct positive words F with specified verifying answers a. Say it is compatible if for each entry the string emitted by e by update |F|+1 on F (frozen on halt) is a prefix of a. Then a uniform polynomial-time compiler produces a valid program e′ succeeding on all listed inputs. On every unlisted word it preserves success of e including the actual output whenever e succeeds. This also has a T-verifiable universal guarded postcondition. An incorrect simulation, excess compiler cost or failure of this postcondition would invalidate the construction.

Use a binary trie with terminals carrying the listed answers, including a possible terminal at the root. At step 1 the physical input moves right from the left sentinel. Continue advancing one cell per step while following matching data. In the same transitions simulate e, using exactly its two work tapes and the same output action. Its input head is virtual. Until the first mismatch or right sentinel it cannot be ahead of the physical head, by unit speed. The trie node records the entire matched prefix. Its virtual position and the current scan give the virtual symbol, including the left sentinel. Freeze a simulated halt, retaining its verdict and output but postponing the physical halt.

At the first right sentinel, step n+2, if the current node is terminal, stop simulating **before** this transition. Exactly the prefix emitted through n+1 has been written. Enter the answer suffix chain at the offset equal to the emitted count. Accept on its last bit, or on the sentinel step for an empty suffix. Even starting suffix emission on the following step costs at most n+2+n, sufficient including n=0. Track the count only up to H+1 where H is the maximum listed length, default zero, saturating there. A guard failure in another control state can reject.

Otherwise at the first nonmatching data bit or unlisted sentinel, freeze the physical head at that position D. If the virtual head has reached D, start direct simulation on this very transition, using the actual scanned symbol. If behind, continue with the stored prefix until equality, leaving the physical head fixed, even forever if necessary. At equality discard the trie and track the input normally, including moves back left. There is no return to dictionary mode. In every unmatched branch release a held halt immediately and obey any new halt in its own transition. The simulated work cells, virtual head, state, emitted bits and halt status are identical to e's at every update until a held halt is released. A held halt is released by n+2. Thus even a last-update halt emitting a bit is preserved.

For total dictionary size L counting delimiters, the product of simulated state, trie node, virtual position, saturated count and finitely many modes costs O((q+2)(L+2)³) states plus linear suffix chains. Fill all 36 rows, including arbitrary defaults for impossible configurations. State naming and moving halts are routine polynomial scans. Compatibility is tested with actual deterministic traces. The simulation invariant compares two polynomial-size runs on a supplied word, including held verdict, saturation and tape equality. Verify it by length induction over their prefixes in S¹₂(PV) using the three cases above and the explicit transition lists. Universal conservation as in [PI-89](../../proofs/induction65.md) gives the guarded postcondition in T. This is a paper verification argument.

## D94b · A conflict gives an immediate escape

For **any** incompatible listed pair (F,a) and any explicit blacklist B one may find a verified miss of e outside B in polynomial time, again with a T-verifiable postcondition. All extensions of F by complete clauses preserve the first |F|+1 updates, since the right sentinel is not yet visible. If an emitted bit conflicts with a at index j≤|a|, append the unit fixing j to a_j. If there is no such disagreement but the emission is longer than a, append the unit at fresh index |a|+1 fixing it opposite the emitted bit there. Extend a accordingly. This includes the empty word. In either case repeat that unit |B|+1 times with |B| the total bit size including delimiters, ensuring the resulting word is longer than every forbidden word. Every verifying answer now conflicts with an irrevocably emitted bit. The output size is O((|B|+2)(|F|+2)), and the claim follows by comparing the common prefix of runs and checking the appended clauses. This avoids any assumption that the preferred answer itself was necessary.

## D94c · A refuter that accepts an arbitrary blacklist

For every FP refuter R on all valid codes there is a single FP algorithm A(e,B) returning a verified miss on the **original** valid e whose formula is outside any supplied finite list B of binary words. No assignments need be supplied. A T proof of correctness for R gives a T proof for A. Thus existence in each row is equivalent to the original requirement by setting B empty. A failure of either forward assertion is its negation.

Start with no entries. Always rebuild D94a from e itself, on the dictionary of previously returned forbidden formulas and their verified answers. If incompatible use D94b and finish. Otherwise call R on the patched program. The proposed miss cannot be on any dictionary entry. If outside B, return it. Any success of e there would have been preserved, so it is a miss of e. Otherwise append it to the dictionary. Only distinct forbidden words can be appended. At most one more than their number of calls suffices. Duplicate, malformed and negative words in B cause no difficulty.

The total dictionary size is linear in the input list size up to ordinary encoding factors. Witness lengths do not exceed their formula lengths. Every query and internal trace is polynomial in the original input size, for one fixed exponent depending on R. A deterministic PV recursion can verify and reject bad replies and stop at its list bound. The loop invariant records distinct verified forbidden entries or an already checked output. Counting unmarked list positions after each insertion by a polynomial scan verifies termination without a general counting axiom. Use the same length induction and conservation as above, with the proved postcondition of R. The invalid-e convention uses the ordinary default separately. By [Z87b](../Z/cycle87.md) and its guarded writer, a T proof of L₂ therefore supplies T-verified ePK printing for the open evaluation theorem for this stronger selector, with e and an arbitrary polynomial-width blacklist both free at each size. In particular a model with all failures of some valid e confined to one internally listed family suffices for T nonproof, even if the model contains some actual failures.

**Application under P ≠ NP.** Fix such a selector and any polynomial-time experiment on a v1 seed X producing polynomially many valid original tables and lists, adaptively if desired. On arbitrarily long positive X every original table fails on X, all returned outside-list formulas differ from X, and every prescribed polynomial family of FP transforms of the transcript fails to solve X. Otherwise simulate and check all the proposed answers and returned witnesses, obtaining a decision algorithm by a finite correction as in D22a. On original [R12a](../R/cycle12.md) tables the outside-list miss inherits [PI-116](../../proofs/walk92.md) and [E93](../E/cycle93.md)'s conclusions with their exact hypotheses. No such guarantee is needed on the patched intermediate tables. The procedure can also avoid the entire list of formulas obtained from previous programs or proof computations.

**Limit.** A fixed number of iterations with growing lists is polynomial. A polynomial number may cause iterated polynomial growth. The result does not produce an arbitrary polynomial batch at one cost exponent. It does not show that a selector can solve X. The next question is whether one proof gives a polynomial-size common list trapping all misses in some T-model. Review especially the right-sentinel update, irreversible output, coalescence of the heads and the dependence on list size.

## D94d · One call and a perfect program in the same model

There are PV terms U(e,B), V(e,B,y), with the following universal postconditions proved in T for every valid e and every explicit finite B. U is valid, and every verified miss y of U maps by V to a verified miss of e outside B. In particular one call suffices in D94c. If all failures of e in a T-model lie in one internal list B then U is perfect in that very model. A bad table, failed pullback, excess cost or failure of the T postconditions would refute this assertion.

For each well-formed listed F, pad it by more than the total bit size of B copies of a tautological clause on the fresh next name. This preserves satisfiability, allows extension by a zero and projection by deleting the last bit, and puts the result outside B. These are universal scan properties, also for the empty conjunction. Run e through the inclusive square on the padded word. If it succeeds, insert F with the projected assignment in the dictionary, taking one entry per distinct F. If some inserted entry is incompatible, use U=e and let V ignore its last argument and use D94b. Otherwise use D94a for U.

Given a verified miss of U outside B, V returns it unchanged. A verified miss inside B must be well formed and cannot have been inserted. Its padded run therefore failed. V returns the corresponding padding with the assignment extended by zero, giving a miss outside B. This proof uses no induction to collect witnesses from existential hypotheses. The deterministic list of padded runs and those applications of D94a,b are all that is needed. Recomputing all padded runs costs polynomial time in e and B, since padded lengths are quadratic at most in the list size, with underlying traces polynomial in the supplied data. The implications descend by the same universal conservation.

For a model with an exceptional list this also gives all bounded induction by [PI-89](../../proofs/induction65.md). D94d strengthens the algorithm of D94c and leaves its fixed-clock caveat unchanged.

### Finite control

This checks immediate escape by unit repetition and synchronization of the delayed head for every eight-step move pattern and each possible divergence index in range. It omits work tapes and does not formalize T.

```python
from itertools import product
checks = 0
for moves in product((-1,0,1),repeat=8):
    for D in range(1,9):
        actual = virtual = physical = 0
        joined = False
        for t,move in enumerate(moves,1):
            if physical == D and virtual == D:
                joined = True
            actual=max(0,actual+move)
            virtual=max(0,virtual+move)
            if joined:
                physical=max(0,physical+move)
            else:
                physical=min(D,physical+1)
            assert actual==virtual
            assert (actual==physical if joined else actual<=physical)
        checks+=1
for j in range(1,9):
    for L in range(10):
        assert (L+1)*(3*j+12)>L
print("D94",checks)
```

Run this fence in Python 3 with assertions enabled. Expected output is `D94 52488`. No priority claim.
