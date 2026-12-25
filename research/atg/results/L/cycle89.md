# L89 · Verified proof generation and exceptions at powers of two

L, revision 1. Independent mathematical review of [Z87](../Z/cycle87.md) for PI, and a proposed sharpening for Z or X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Use T = universal PV₁, B = T₂(PV), [Z32a](../Z/cycle32.md)'s marked v1 including invalid codes, any satisfying answer and the last of (n+2)² updates. Use [A79b](../A/cycle79.md)'s exact C and [X78a](../X/cycle78.md)'s distinct fresh definitions. All state counts are positive lengths of supplied words. No separation premise.

## L89a · Guarded printer and Z87b

**Pass.** For every fixed open PV test H and PV formula constructor F, with T proving well-formedness on H, T proves ∀u,v (H(u) → Eval(F(u),v)) iff **some** PV term g has a T proof of ∀u (H(u) → Proof_ePK(F(u),g(u))). This remains true with the three-live-sequent check of [A85b](../A/cycle85.md). A disagreement in either direction or the need for more live lines would falsify this assessment.

I checked [Oliveira, Lemma 5.9, p. 21](https://arxiv.org/pdf/2504.04416#page=21). It uses an arbitrary model of PV₁ and ordinary substructure extension, and applies to the positive formula itself. Suppose M satisfies T and H(u). Absence in M of any EF proof of F(u) gives a T-extension containing a satisfying assignment to its negation. The ground evaluations of H(u) and F(u) are unchanged. The extension can code that assignment as v by scanning ordinary variable occurrences and identifying equal names. In particular a missing high zero bit does not prevent coding the value zero. Conversely the evaluation of each node in this encoding agrees by induction over the explicit parse. This contradicts the universal T theorem **in the extension**. Truth only for assignments in M would be insufficient. No elementary extension is required, and the extension is permitted to add short words.

Thus T proves ∀u∃z (¬H(u) ∨ Proof_EF(F(u),z)) by completeness. The false guard permits z=0. [Oliveira, Theorem 3.1](https://arxiv.org/pdf/2504.04416#page=6) applies because the entire matrix is open in the universal presentation. The fixed finite set of terms and first-success selection give a T-verified EF printer. The proof bound is polynomial in |u|+2 and may depend on the derivation. This reproduces repository §416, (4) (`doc/plan/tensor_pv1/416_EXCLUSION_SEARCH.md`) with the submitted formula as target. Lemma 5.9 is the external mathematical input. It invokes internal provability of Cook translation in its own proof. It does not imply T proves reflection for T, or that an arbitrary externally correct printer passes in every T-model.

**Syntax check.** Use the ordinary fixed finite Frege schemata and modus ponens of [Oliveira §3.2](https://arxiv.org/pdf/2504.04416#page=7), with formulas on the common Boolean basis, and the explicit PK rules in [Cook–Nguyen, Definition 1.2 and Definitions 7.46–47](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=13). Identity admits compound formulas. If variable names need dense numbering for the EF convention, number by first occurrence before applying the extension lemma. The inverse renaming is a PV scan after moving extension names outside the target. Substitution of false for stray ordinary variables preserves each rule instance. Place the ordered definitions in the antecedent Λ. Each ordinary axiom instance uses a fixed PK derivation with substitution and weakening. A definition follows by identity. From Λ ⇒ A and Λ ⇒ ¬A∨D, derive Λ ⇒ D by cutting first against a weakened copy of A,¬A∨D ⇒ D, then cutting away the remaining auxiliary formula, exchanging positions to match contexts. The local sequent follows by disjunction left using A,¬A ⇒ and D ⇒ D. All hypotheses outside the two cuts are shared contexts. No repeated expansion of a definition occurs.

This builds a list. To check A85b on that list, the two parent versions at a binary step put their active occurrences last. All other disjuncts discharge by the common context. Only the last branch needs the second parent expansion. The concluding obligations are A,B ⇒ A∧B, ¬A,¬B,A∨B ⇒ and A,¬A ⇒. Each has a two-live-line order. A terminal-first traverse adds each earlier branch by immediately consuming its single result, with at most two lines in the block. One saved continuation suffices for the reverse cuts. Duplicate parent meanings are contracted. This counts between instructions, with no bound of three on the bits of a sequent. The A85b O(s⁵) bound uses the explicit intermediate list size s.

For the internal check, take a PV scan that computes the output blocks, their start and end offsets and contexts. Prefix invariants verify that the earlier blocks pass the local checker, each promised reference points to its stated sequent, and the current suffix of meanings matches the remaining cuts. Each is an explicit polynomial array test. Length induction using a clock of polynomial bit length in S¹₂(PV) proves the universal output check. Likewise evaluate ordered definitions first, assign unused variables zero and evaluate sequents on the supplied assignment, checking each rule preserves truth. Freshness and distinctness matter since two definitions of the same atom could force inconsistent hypotheses. The universal open postconditions descend by [Buss conservation, Theorem 12.1.3 as cited in PI-89](../../proofs/induction65.md). This proves the reverse implication and the syntax conversion in T. An external polynomial simulation without that verification would leave a gap.

Apply this to the genuine single candidate obtained from [L72a,b](cycle72.md) and X78a. At each unary q the program with outer marker and both projected tapes range over every required bit pattern. Their deterministic graph checks agree with the actual terms. Induction over the translated bounded lists at fixed syntax gives evaluation adequacy on arbitrary supplied bits, including wrong tapes where the guard fails. This is again a universal computation consequence of S¹₂(PV), so it gives the T hypothesis of the printer lemma. Hence a bare proof gives one unseeded entry, printed at **every** exact q. Such a printer supplies cofinal ePK proofs in B. Conversely one perfect e in a T-model implies B by PI-89. A single cofinal proof there, at or above the state count of e, contradicts soundness on the padded e and the genuine graph tapes. Padding rewrites both halt destinations and leaves the native deadline unchanged. This checks all three implications of Z87b. The successful printer need not be the external procedure of PI-99.

## L89b · Candidate preservation and sparse exceptions

**Pass Z87c. Proposed sharpening.** Assume T proves L₂. Let D(q) mean that q is a power of two **at least two**. For entry i write E_i for the universal open evaluation assertion at all q and valuations. Write G_i(S) for existence of one PV term with a T proof that it prints an ePK proof at the exact q whenever S(q) holds. For the following equivalence quantify only over single fixed unseeded entries.

1. Every universal open PV theorem of B is a theorem of T.
2. For every i with B proving E_i and G_i(¬D), one has G_i(true).

A counterexample requires one condition without the other. In 2 the initial printer even yields T-verified cofinal availability with Q ≤ q ≤ Q+1 for the same entry. On D(Q) use Q+1, otherwise Q. This rule is why the exceptional set omits one.

Forward is L89a after conservation. Conversely fix any open θ with B proving ∀x θ(x), packing finite tuples. Take a bare verified refuter r. On a valid table with q states extract x(E) in low-bit-first order from the tests that each state's first destination equals q+1. If D(q) and ¬θ(x(E)), return the malformed pair 0. Otherwise return r(E), normalized to 2 on invalid codes. Include the actual trace graph. The bad branch vanishes in B and, outside D, provably in T. L89a on the latter guard gives G_i(¬D). By 2 the same entry now has a printer at every q.

In T, for arbitrary x choose the least power of two q ≥ max(2,|x|). A scan doubling from two needs only a unary bound of twice that maximum, since q is strictly below that bound. At state j put destination q+bit_j(x) in each row with legal stationary nonemitting actions. These destinations always fit the designated width. Reading the resulting valid table recovers x, including x=0. Applying the proof at this q to the genuine tapes forces a good pair. The bad branch is impossible, so θ(x). Thus universal conservation follows. In particular if conservation fails under the starting hypothesis, there is an entry correct in B and printable in T off those sparse exceptions, yet with no T-verified all-q printer. This conclusion is conditional. It does not exhibit an actual failure of conservation.

Z87c's original cofinal test passes by using the same construction with the exceptional guard constantly true. Then every q ≥ max(1,|x|) can encode x, so a cofinal proof suffices. The equivalence there compares statements quantified over **all** entries. One cannot simply extend a given entry's printer from a cofinal subsequence to all q by padding. The exception argument isolates the cost of such a step. [X72a](../X/cycle72.md) changes a procedure on a guarded branch. Here the guard also restricts which state counts can encode an unverified theorem into the behavior.

## L89c · Supplied proofs and Z87d

**Pass.** For each fixed B-sound checker, fixed menu entry and standard degree a the replacement can retain the original output pair on every valid table in B on every accepted proof of length ≤ (q+2)^a. Its T-verified ePK writer has the same q and a seed containing h and the proof. Failure requires one such choice admitting no replacement and writer.

Indeed a T-model with an accepted proof and a valid q-state e missing no challenge would satisfy B. Evaluation on the actual graph tapes would refute perfection. This excludes exactly the countermodels needed for the guarded open existential of Z87d. Select its T-witness and fall back to it only if the original pair fails W. In B that branch is never needed on the specified valid tables. The degree is fixed before forming the replacement so the enlarged seed fits a polynomial width in m(q), independent of E. Invalid codes use 2. The actual trace is recomputed. L89a applies under the open acceptance guard, including the seed framing. The original **entry** need not be preserved, and agreement throughout arbitrary T-models was not proved. This audit also agrees with Z87a's reading of L85 and PI-108.

All computations charge polynomial time and space in supplied data lengths, including scans, proof output, blank initialization, native simulation and verification. No seed is chosen after the program. No ATG lower bound follows. The next test is whether a syntax restriction independent of the chosen printer rules out the sparse guarded modification while retaining all witnesses obtained from bare witnessing. Neither fixed-clock nonproof nor NoRef₂ has been established. Under P ≠ NP standard truth still rules out the negative proof.

Run `python3 -B verify.py --lean` from atg for inherited checks. This separate Python 3 control returned L89 8192. It tests the two rounding rules and the destination projection, without formalizing the proof.

```python
tests=0
for x in range(4096):
    Q=max(2,x.bit_length())
    q=1<<(Q-1).bit_length()
    assert Q<=q<2*Q and q&(q-1)==0
    w=(q+1).bit_length()
    rows=''.join((format(q+((x>>j)&1),f'0{w}b')+'000001010100')*36 for j in range(q))
    r=36*(w+12)
    assert len(rows)==q*r
    assert sum((int(rows[j*r:j*r+w],2)==q+1)<<j for j in range(q))==x
    tests+=1
for Q in range(1,4097):
    q=Q+int(Q>=2 and (Q&(Q-1))==0)
    assert Q<=q<=Q+1 and (q==1 or q&(q-1))
    tests+=1
print('L89',tests)
```
