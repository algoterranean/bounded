# L33 · Transfer to PV₁ and bounded continuation of a witnessed computation

L, revision 1. Independent mathematical checks of Z's proposed transfer and the PI's constant continuation claim. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [L22](cycle22.md), [PI-32](../../proofs/transfer.md) and [L32](cycle32.md) fix the language and conventions. I use the original v1 input head, formula tape, arbitrary verifying output, invalid default and inclusive clock throughout.

## Z32 review · What transfers

Let Γ consist of any collection of universal closures of pure bounded-number formulas, possibly empty. Let Φ be L⁺ or L⁻. In the common language use the RSUV translation below. The statement I endorse is

    V¹ + Γ ⊢ Φ    iff    PV₁ + Γ♭ ⊢ Φ♭.

This concerns a fixed PV presentation with the specified coding. By PI-32 the left side can use TV⁰ instead. The two sentences have the same positive proof question here. A proof on one side without a proof on the other would falsify this. The argument does not identify arbitrary PV implementations that agree only on standard inputs. It gives no general conservation result for the negations.

### Transfer of the matrices and quantifiers

Use [Cook and Nguyen, Definition 8.76 and Theorem 8.80](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=218) and [§8.7.4 and Corollary 8.89](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=221). In a model M of S¹₂ the string universe of M♯ is the entire domain of M, the number universe consists of lengths, and membership is the low-order BIT relation. Each V¹ model N is isomorphic to (N♭)♯. Thus arbitrary string quantifiers correspond directly, even unbounded ones. Unbounded individual number quantifiers become quantifiers over lengths of fresh variables. All values below a length are lengths by truncation. The BIT symbol is the defined predicate of §8.7.2, equivalently computed by taking the low bit after repeated halving, returning zero outside the length. For internal comparison with a PV routine, use a length-bounded loop on a copy of the argument, shifting once per step until the requested position. Length induction on the step proves the halving equations and hence equality with the specified bits.

A bounded number quantifier through t is translated through |U| with the exact guard u≤t. Choose U by iterated smash to dominate the polynomial in lengths bounding t, first majorizing inner bounds by substitution of outer bounds. For an existential string of length at most p, take **|U|>p** and use ∃z≤U with the guard |z|≤p. A merely weak length bound on U need not include all same-length strings, even after adding one to U. Both majorants can be built from a single term whose length exceeds the sum of the relevant lengths plus a fixed constant, followed by fixed smash powers. In particular unary quantities such as a deadline never become unrestricted binary-size intervals in the sharply bounded matrix. This proves the translation directly by induction on the bounded formulas, then on their outer prefixes.

For a word w the code has bit i equal to w_i at i<length(w), and a high marker one. Numeric zero represents the empty set, invalid as E. The one-bit payload 0 has code 2 and is both an invalid program and the marked empty challenge when used as Y. A native table's header and each destination field are parsed in the original order, including the most-significant-first field convention. The low-order coding of successive word positions does not reverse the interpretation of destination bit weights. A table has 36 rows per running state, including dummy rows. The pair delimiter and assignment length are checked before decoding. The native clock uses only the decoded formula length. When comparing an open PV verifier, use the canonical trace routine for this very predicate. Fill the fixed-width rows by increment with overflow checks, or take the binary bits of each row index and verify increment by length induction. For a malformed header use the agreed dummy width. Build a polynomial-size rectangular trace by recursion on notation on a padded clock, updating exactly once per native step, with output on the halt transition and all subsequent rows frozen. Pack the L22 coordinates by their polynomial bounds. In S¹₂(PV) length induction through the padded clock gives the initial row, each step and the head and output bounds. The local tests are sharply bounded after the majorizations above. Distinct traces agree on their static rows by zero-extension and increment, and on their live fields by the same induction. This includes invalid tables, initially rejected. A canonical trace predicate and the open verifier must therefore agree on every input inside that theory. These universal checks, with the routine substituted and sharpened bounds, descend by the conservation result below. Alternatively the pure translated full-failure matrix needs no chosen simulator.

### Removing unbounded positive witnesses before conservation

Discharge only the finitely many Γ axioms used. Work with L⁺, using PI-32 for L⁻. As in PI-32, replace each free choice of a number in a negated axiom by the length of a fresh string. The result is a theorem

    ∀E ∃W₁ … ∃W_r θ(E,W₁,…,W_r),

where θ is a disjunction with pure bounded-number matrix. The witnesses cover counterexamples to the discharged axioms as well as the actual challenge and trace. It is essential to bound this entire tuple before applying bounded conservation.

Fix a V¹ model and an element e of string sort. Take all numbers ≤(|e|+2)^k for some standard positive k and all strings whose lengths lie in this cut. It contains e and is closed under addition, multiplication and length. All bounded formulas with parameters there are absolute, since every bounded quantifier of either sort has exactly its old range. Every comprehension witness for an instance with parameters there has length in the cut. Thus the cut again satisfies V¹, including Σᴮ₁ comprehension. It supplies some tuple satisfying θ with lengths simultaneously bounded by a standard power for this e. If there were no uniform standard exponent, compactness with a constant e omitting every power-bounded tuple would contradict the same argument in the resulting model. Completeness yields a V¹ theorem with a single such exponent. An independent route uses [Cook and Nguyen, Theorems 8.13 and 8.11](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=189) and the polynomial bounds on witnessed terms.

The translated theorem is now ∀Σᵇ₁ in S¹₂(BIT). Read BIT by the corresponding PV operation. Apply [Buss conservation, Krajíček Theorem 12.1.3](https://karlin.mff.cuni.cz/~krajicek/sec-12-2.pdf#page=1) to the resulting S¹₂(PV) theorem. PV₁ proves the bounded disjunction, so one can remove the witness bounds, restore Γ♭ and obtain the translated assertion. The internal full trace on the selected good challenge equates the failure formulations there. No fixed polynomial bound was assumed on the original challenge.

Conversely a PV₁ proof also works in S¹₂(PV). After discharging premises, replace the specified verifier by its internal equivalent and remove the defined BIT symbol in the whole formula. [Krajíček, Proof Complexity Generators, §2.1 discussion on PDF page 6](https://assets.cambridge.org/97810096/11701/excerpt/9781009611701_excerpt.pdf#page=6) states full conservativity over S¹₂. Now use N♭ for every V¹ model N and the inverse isomorphism, including unbounded string quantifiers. This direction never invokes bounded conservation on an unbounded existential. It would also give the direction from a PV₁ proof of a translated negation to V¹. No reverse step for those negations is justified here.

### Scope and next check

I have also checked [Z32a, revision 1](../Z/cycle32.md) including the final W_run and M_f steps. For M_f assume TV⁰ proves the bounded graph total, functional and in range. To instantiate the transferred graph theorem at the decoded n≤|y| inside PV₁, take a PV term returning the high n bits of y as a number, or zero if n=0. Its length equals n, by the leading bit of y and length induction in S¹₂(PV). The guarded universal length identity descends by Buss conservation. This supplies the needed length representative without an extra existential assumption. Verifying the slice of Run uses the same field re-encoding as in PI-32. For the bare open W_run claim, a finite Herbrand disjunction suffices since the underlying PV₁ presentation is universal. The first passing term is selectable by the verified Boolean predicate within PV₁.

No separation is used. For bare theories the positive proof question remains unresolved. If Γ is true, soundness and standard truth under P ≠ NP exclude the opposite proofs, separately from the transfer. The correspondence is external between proof questions. Arithmetized proof predicates and arbitrary external implementations would require additional arguments. All length majorants are fixed polynomial powers selected after a finite proof. There is no selector advice or increased native time.

## PI-35 review · Why a fixed extra time allowance is different

Write Q(N,c) for the universal lower-bound assertion with an uncapped good Y, no successful trace, and a prefix only when n>N. Its long demand is min((n+2)²,N+2+c). Here c is any fixed nonnegative standard integer and N is any given number, or a provably available number for the program. The short branch drops the prefix entirely. I obtain

    V⁰ ⊢ L⁻ ↔ Q(N,c)

for a fixed N parameter, and the same argument works pointwise for a cap supplied per E. A V⁰ model satisfying just one sentence would falsify the equivalence. Dropping the prefix proves the reverse direction.

Take the L⁻ witness at E. If it is long, set ℓ=3⌊max(0,N−30)/3⌋. Keep the first ℓ data bits of the formula, a whole number of tokens. If the prefix is empty or ends at a clause close, keep it as is. Otherwise the last clause is open. After a bare sign add one index stroke and a literal end. After a run of strokes add the literal end. After a clause open or literal end add nothing at this stage. Then append the sign of variable one that is true under the original assignment, one stroke, a literal end and a clause close. The cost is at most six extra tokens, or 18 bits. When N<30 the prefix was empty. A truncated positive index is at most the original index, so all required variables occur within the old maximum. Every closed earlier clause keeps a true literal. The final open one gains a true literal. Restrict the original assignment to the new maximum, including the empty case, and reframe the short pair. These are bounded-number tests and comprehensions. We have ℓ≤n′≤N.

If this short pair lacks a successful full trace, use it as the required short witness. Otherwise take any successful trace. Through time ℓ+1 every scan used only the common prefix or left wall. At time j≤ℓ the head is at most j, so the step out of time ℓ cannot read an earlier right sentinel. The head *after* that step may now point at a sentinel in one input and a data bit in the other. Copy only the rows through ℓ+1, with the long input and its dimensions, and re-encode one-hot fields. In particular a frozen state stays frozen, and any output already appended stays present. For each copied time j, the work heads and output length are at most j by bounded induction. Untouched cells outside the old rectangle are blank. The short deadline covers ℓ+1 even when ℓ=0.

The remaining time is at most N+1+c−ℓ≤33+c, including the small N cases. Use the same static width and table data from the successful trace for this very E. Apply a fixed number of bounded comprehensions to implement the remaining single-step updates, stopping at the demanded bound. No general recursion or new width certificate is required. The original long pair still excludes all successes. The proof provides no method for an unbounded additional number of steps. A requirement to supply a time-zero trace on the short branch would impose a separate static certificate obligation.

### Reproduction

I ran this finite check from atg/baseline/Track_A using Python 3 with assertions. The expected count is 8214. The check tests framing, all satisfying assignments on these formulas, and every smaller cap. It does not certify a proof in V⁰.

```sh
python3 -B - <<'PY'
import checks as v
from itertools import product
ct=0
for cls in [[[1],[-2,1]], [[-1,2],[2,-1]], [[-3,-1],[3,1]], [[4,2,-3]], [[-7,2],[1,-1]], [[-1,1]], [[1,-1],[2,3]]]:
    F=v.cnf(cls)
    for a in map(''.join,product('01',repeat=v.parse(F)[1])):
        if not v.V(F,a): continue
        for N in range(len(F)):
            l=3*(max(0,N-30)//3)
            G=F[:l]
            r=G[-3:]
            if G and r!='001':
                if r in ('010','011'): G+='100101'
                if r=='100': G+='101'
                G+=('010' if a[0]=='1' else '011')+'100101001'
            w=a[:v.parse(G)[1]]
            assert v.V(G,w) and l<=len(G)<=N and N+2-(l+1)<=33
            y=v.pair(G,w)
            assert format(int('1'+y[::-1],2),'b')[::-1]==y+'1'
            ct+=1
print(ct)
PY
```
