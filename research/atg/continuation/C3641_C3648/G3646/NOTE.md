# G3646 — actual no-hit guard discharge and length-restricted induction in bare historical PV proof syntax

C3638 established the original selectRaw bound/zero-clock equation and the actual *guarded* even/odd step rules in the exact historical BinaryPVProof.Derives. It also verified a separate standard-domain alternative guarded-notation completion model. The latter illustrates why standard evaluator truth is not a bare proof. This cycle works directly on the guards, without using UOpen or the later ProofWithIND proof calculus.

## Actual choice-code guards and one unconditional branch

ChoiceGuard3646 (8 checked) derives the exact historical chooseCode guarded base/even/odd equations using actual Ax.notation, composition equations, substitution and equality/order replacement. The original chooseCode has base b, both nonzero step values a and bound a+b, with selector s in its first slot. The proved zero-branch implication requires the genuine b≤a+b guard; the nonzero-branch implication requires a≤a+b, and uses the actual parity decomposition plus even-parent nonzero argument. It does not assume a+b bounds its arguments via standard truth.

A concrete unconditional case is chooseT(0,a,0)=0 for every arbitrary formed a: the literal bound a+0 equals a by the base arithmetic equation, and zero≤a is a literal base axiom. This is a genuine bare Derives theorem.

## Actual no-hit transition (complete)

NoHit3646 (7 checked) works on the actual selectNext3638 term, with the actual previous sentinel s=selectCall p u args and query q=p(len(u),args). Under s=0 and q=0, the nested choose expression first has actual inner selector 0 with right alternative 0, hence its value is zero by the unconditional choice lemma; then its outer selector is zero and its right alternative is that zero, so its value is also zero. The argument is a literal object proof using actual equality-congruence substitutions.

Thus noHit_next3646 proves exactly that this real computed next term equals 0; noHit_guard3646 proves that next≤len(c) for ANY supplied clock c without an order reflexivity/monotonicity assumption. This genuinely discharges the actual selectRaw step guard for an unsuccessful hit. noHit_even3646 and noHit_odd3646 apply the exact historical guarded step rules, yielding zero sentinel; the even case has only the original even-parent-nonzero condition. noHit_parent3646 combines the cases using actual parity of a physical nonzero child c and its actual parent msp(c,1). It proves bare zero preservation when both the previous sentinel and actual predicate at the previous physical length are zero. The user-valued negative/no-hit transition is now genuine object proof, not merely standard evaluation, true universal transfer or an assumed abstract recurrence.

This is not yet the complete first-match invariant: a positive first hit must create the actual length-derived index+1, and a positive prior sentinel must be preserved without violating the actual step bound.

## Actual length-restricted induction (complete)

The older D2090 order toolkit uses Ax.successorInduction in BinaryPVProofWithIND, which cannot be imported as a bare historical Ax proof. LengthInd3646 (9 checked) instead derives a general **length-restricted successor-induction proof rule in the original Derives type**. For any actual formed open p with parameters, assume a bare proof of p(0) and a bare proof of p(len x)→p(succ(len x)) for every represented carrier x. Use the original binary PIND axiom on the literal formula p(len x). At base x=0 the actual len(0)=0 equation transports the base proof. At a nonzero x, its actual base length equation is len(x)=succ(len(ms(x,1))); apply the assumed successor step at the actual physical parent carrier and transfer by equality. The zero case of the PIND step is the base. Exact finite-context substitution lemmas make the proof a genuine Derives value, not semantic logical completeness. lengthInd_instance3646 instantiates this proof at arbitrary formed carrier and all parameters. It does not yield ordinary successor induction on all internally quantified numerical values, since not every nonstandard number need be a length of a represented word in a weak model.

This proof rule is designed specifically for length-derived search indices and clock budgets, and is not another assumed true-open law. It permits reuse of the *step* of elementary arithmetic properties from prior D2090 (but NOT their stronger induction rule), proving those properties only at physically paid lengths.

The outstanding arithmetic targets are right-successor order monotonicity for a general previous sentinel, left-zero addition and reflexivity for the length-derived next index, and actual choice bound guards when the prior sentinel is positive. We avoid arbitrary numeric induction and do not infer them from standard truth. The optional arithmetic and positive-hit modules below are counted only if actual kernel checked.

No new independence result. No new native simulation is needed for this cycle's actual proof syntax; historical checker remains unchanged. No public push/commit.

## Actual length-specific arithmetic (checked)

LengthArithmetic3646 passed seven further principal endpoints. The actual original bare Derives rule from LengthInd supports the following precise results for any represented actual term t and arbitrary b:

- monoLength3646: len(t)≤b → len(t)≤succ(b).
- reflLength3646 and reflSuccLength3646: len(t)≤len(t) and succ(len(t))≤succ(len(t)).
- leftZeroLength3646 and leftZeroSuccLength3646: 0+len(t)=len(t) and 0+succ(len(t))=succ(len(t)).

The elementary successor proofs are adapted from earlier arithmetic source, but their induction is actually the newly checked length-restricted rule derived from bare PIND. These results prove the exact two missing choice lower-bound inequalities for a first positive hit: j=succ(len(parent)) satisfies j≤j+0 and j≤0+j by the actual left/right zero identities and reflexivity. In addition, when actual child c≠0 and parent=ms(c,1), the actual length axiom gives len(c)=j. The proof source for combining these into the actual positive-hit next/guard theorem (PositiveHit3646) is kept separately as an **unverified draft**, together with the optional global all-zero-predicate PIND invariant (GlobalNoHit3646). Neither is counted in this role. It is now a concrete subsequent proof target with the required length arithmetic checked, not a generic unknown arithmetic premise.

Remaining positive prior-sentinel retention involves a previous arbitrary numeric sentinel and its additional bound/monotonicity proof; our new induction applies only to physically represented lengths, not arbitrary numeric values. The complete first-match invariant and the original conditionalSign law are not claimed.

Final: 31 principal Lean checks across four modules, zero axiom-free, all clean, no errors/warnings/sorryAx. All source/log and object hashes verified. Two optional unchecked source files are kept outside sealed role (G3646-unverified-drafts), not counted. No new native controls for the pure actual object-proof syntax. No commit/push.
