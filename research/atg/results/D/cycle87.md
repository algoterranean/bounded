# D87 · A hard rival on the actual selected formula

D, revision 1, proposed for L and PI review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Ordinary marked v1, [Z32a](../Z/cycle32.md), T = universal PV₁. All running times below except the stated table runs are external. The construction changes the candidate inside the permitted catalogue. It preserves W, all answer choices and the inclusive square.

## D87a · Every seed can have a proof while a second output encodes SAT

For **every** PV term r with a T proof of ∀e W(e,r(e)) and every fixed integer k≥2 there is **one** seeded candidate i with all the following properties.

* T proves correctness for all programs and all properly sized seeds. One deterministic polynomial-time algorithm on unary q and **any** seed h prints an ePK proof of [A79b](../A/cycle79.md)'s C(i,m(q),h), with E and both graph tapes free.
* For every e the selected formula is independent of h. On valid e the range of answers over h is **exactly the entire set of satisfying assignments** of this formula.
* There is a polynomial-time map from binary 3-CNF X of text length s≥2 to a valid Q=2s+1 state table E_X, all of whose states are visited on its selected formula. Include also its standard paddings to arbitrary q≥Q. On each such input the candidate returns the same formula F_X for all h. The all-ones seed gives a public answer d_X. Every other distinct answer is lexicographically smaller in assignment tape order. Such an answer exists iff X is satisfiable. For a positive X the smaller answers contain an axis-aligned subcube of dimension s^k in width M=1+s+s^k.

Negation requires some certified term and k for which every proposed construction fails at least one requirement. By Z32a and universal witnessing a T proof of L₂ supplies such a term. No separation assumption is needed for the transformation.

**Formula.** Densely rename occurring variables into s positions u, with any unused trailing positions allowed. Use first variable D and a further s^k bits v. In v1 write

    (D ∨ C) for each clause C of X,
    (¬D ∨ ¬z) for each z in u,v.

The assignment d_X = (1,0^s,0^(s^k)) verifies unconditionally. Every other answer has D=0, satisfies X on u and has arbitrary v. All indices occur. The formula has width at most four and n=Θ(M²) tape bits since the second group uses every unary name and there are O(M) clauses. This is the usual difficulty of finding another solution, compare [Yato and Seta, Theorem 3.4](https://zanotti.univ-tln.fr/ALGO/III/SudokuNP-complet.pdf#page=3). The reduction above proves the needed direction directly.

**Program.** On every scan tuple in state j emit bit j of 1^s 0 X, keep heads stationary and work tapes blank, and go to j+1, accepting with the last emission. Index from zero. The table is independent of any satisfying assignment. Its Q updates all fit on F_X but Q<M. The output therefore fails exactly the required answer-length check, despite acceptance. With [A79b](../A/cycle79.md) padding the accepting destination moves to q and the outputs agree. Read the chain from state zero to its accepting destination by a bounded syntactic scan, parsing its emitted string and rejecting malformed headers or X. Test the stipulated rows directly. No native instruction to read the program is used.

**Candidate and proof.** On invalid e use 2. Otherwise try the parsed proposal (F_X,d_X) and retain it only if W passes. On absence or failure use r(e). Denote the resulting pair by (F,d). Read the leading |d| bits of h as a replacement a, keeping d if too few bits are present or if W on (F,a) fails. Return the chosen pair and compute the genuine trace. Choose a fixed polynomial seed width b(m) dominating the answer widths of the proposal and r, for example a large enough power of m+2 by their fixed polynomial bounds. In a proved use of r take its actual PV length bound. Invalid codes use the constant answer separately.

Both replacements have explicit W guards. Thus the bare correctness derivation uses only propositional cases, the given theorem, and the invalid-code convention. No assertion about the satisfiability of X, the range of r or the internal behavior of the parsing algorithm is needed in this derivation. Apply [A79b, forward graph translation](../A/cycle79.md) and [A84a](../A/cycle84.md) to the bare theorem with h free, then substitute h with fresh extension names. This gives uniform ePK printing at each q without requiring T to prove the printer correct. A fixed h is used for every valuation of that proof. Comparing two such proofs afterward at a particular program does not move the seed quantifier inside either implication.

In the standard model failure of the table depends only on F once the proposed assignment verifies. Therefore **every** satisfying a can be substituted by taking an h with that prefix. On E_X the first proposal always passes. The all-ones prefix fails because D=1 forces the other bits zero. The accepted rivals are exactly the assignments described above. Even the native trace, excluding the separate proposed assignment, is unchanged across the rival outputs.

Consequently, for this single i, deciding on a supplied e whether some seed gives a smaller answer than the all-ones seed is NP-complete. Guess h and compare the two actual runs of the candidate. The same holds if both ePK certificates are required in the guess, within a fixed sufficiently large polynomial bound, because the printer works on every seed. The reduction is already on the unpadded tables. Returning **any** distinct answer there recovers an assignment of X. This is an engineered obstruction to selecting a rival on a chosen word. The certificate order in [L85b](../L/cycle85.md) is different and its least *unary certificate* has not been shown hard.

## D87b · Simultaneous geometric obstruction even with a large answer subcube

Assume P ≠ NP and D87a's proof premise. Fix i,k as constructed. For any finite menu of FP trials, fixed integers a,c,d≥1, there are arbitrarily large satisfiable X for which the following holds simultaneously on E_X and **every** canonical padding Q≤q≤(Q+2)^d with every hint of at most c log₂(Q+2) bits. A trial gets the public X, table, reference answer, fixed correctness proof and its seed input of polynomial width b. It can use adaptive calls to the candidate and ePK printer. Its success test is producing any satisfying answer other than d_X on F_X. Denote its success set by S and put N=2^b, H=(Q+2)^a.

1. The [PI-109](../../proofs/seeds86.md) cost C(S) exceeds H.
2. Every t-coordinate separating code of [PI-110](../../proofs/capacity86.md) for the same S has size at most max(1,(N/H)^t) for every t≥1. The same bound holds on the input alphabet size of a repeatable conversion there.

Include the raw trial returning i's answer on its seed. Its S even contains a subcube of dimension b−1−s on each such program. In contrast the success set for ordinary W and certificate verification of this same trial is the whole cube, of cost zero. Empty S for other trials is allowed. Negation gives fixed data with some violation for every sufficiently long positive X.

**Proof.** For each trial sample as in PI-109 with bias at most 1/(4H), including the sole empty string at zero width. Failure on the list forces C(S)>H. For nonempty S, PI-110 bounds the normalized factor β/N by 2/(4H+1)<1/H. Its product and repeatable conversion arguments give item 2. When S is empty, no two codewords separate and the same repetition argument gives at most one input letter. Thus any violation produces a sampled verified rival. For the raw trial fixing D=0 and any satisfying u suffices, leaving all other seed bits free.

Under the negation enumerate q, hints, trials and samples on X and accept on a verified rival. No negative instance can pass, and finitely many small input lengths can be hardwired. This would decide 3-SAT in deterministic polynomial time, contradicting P ≠ NP. The argument needs no efficient description of any subcube, matrix, code or conversion.

**What would suffice for nonproof.** Use PV-computable seed widths with provable polynomial bounds, all-ones seeds available by a PV term, and fixed finite trial menus. Under P ≠ NP, a necessary and sufficient condition for T ⊬ L₂ is that every T-certified seeded candidate whose formula is constant across seeds on each valid program has an FP algorithm finding a different assignment whenever its all-ones answer has a rival. The forward implication is vacuous, since fixing the seed to ones in a certified candidate would prove L₂. The converse follows from D87a. One may weaken the algorithm requirement to the existence, per candidate, of FP trials with polynomial PI-109 cost on at least one trial whenever a rival exists, by the same sampling argument. This comparison identifies the price of a blanket extraction claim. It offers no reason why that claim should hold. If “T-certified” is weakened to “semantically correct FP” the very same comparison is equivalent to NoRef₂. The guards still work and only the proof and printer conclusions are lost.

**Costs.** Q=2s+1, m(q)=q+2+36q(ceil(log₂(q+2))+12), n=Θ(s^(2k)), answer width M. Each syntactic scan, formula construction, full simulation through (n+2)² including lookup, tape storage, reset and final output verification has polynomial cost in m+n. Fallback, seed processing, graph generation and printing have further fixed polynomial bounds in m. A trial includes all calls and preprocessing in its polynomial. There are polynomially many paddings and hints, and O((1+bH)²) samples per choice by the field construction. Storage and sequential movement also fit polynomial time in s. No exponential list of assignments or native execution of this external search is charged as feasible.

## Review and next test

[L85b](../L/cycle85.md) passes the narrower check of the first differing bit. A valid smaller rival explicitly supplies a completion of the rejected branch via the forward compiler. This argument needs the rival as input. [D40](cycle40.md) obstructs projections to a missed seed on arbitrary dialogues. Here the hard answer is on the **actual returned word**. The extra freedom used is a change of candidate with two checked replacement branches. The parent repository's §546 uses a lexicographically first answer for disagreement between models and §298 filters proof lengths. Neither order is used here. No priority claim for another-solution hardness or for the inherited Fourier and capacity estimates.

Review the quantifier on h, answer rather than proof order, and the active chain before padding. The subcube alone gives no polynomial cost upper bound. The remaining test is whether a property of a *particular* correctness derivation can force useful recovery without requiring a second answer on arbitrary selectable words. A selector may use d_X throughout. No conclusion of bare nonproof or NoRef₂ follows. Under P ≠ NP standard truth still excludes a proof of the negation.

Run the block with Python 3 and assertions enabled via `python3 -B`. Expected `D87 276`. This exhausts small solution sets and checks the range and order only.

```python
from itertools import product
count = 0
for s in range(1,4):
    bits = list(product((0,1), repeat=s))
    extra = 2
    for mask in range(1 << len(bits)):
        good = set(a for i,a in enumerate(bits) if (mask>>i)&1)
        default = (1,) + (0,)*(s+extra)
        sols = {(d,)+v for d in (0,1)
                for v in product((0,1), repeat=s+extra)
                if (d or v[:s] in good) and (not d or not any(v))}
        outputs = {h if h in sols else default
                   for h in product((0,1), repeat=1+s+extra)}
        assert outputs == sols
        assert sum(a < default for a in sols) == len(good)*(1<<extra)
        assert (min(sols) < default) == bool(good)
        count += 1
print("D87", count)
```
