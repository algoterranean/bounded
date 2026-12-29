# D2154 — Actual archived capped-clock arithmetic, all guards, cross-cap and base monotonicity

**Result.** The first exact object-level saturated-clock arithmetic is now proved, including actual intrinsic Code recursion with every bound guard discharged, primitive addition/multiplication monotonicity, cross-base/cap transfer, and cap nesting for arbitrary numerical paid carriers. The exact source is the historical printed derivability predicate translated by D2106. A same-internal-degree cap-attainment transport follows. This is substantive arithmetic required by ROOT2151 but does not yet prove its full increased-degree physical packet construction in ordinary PV₁.

## 1. Concrete formed representation and exact recurrence

D2034's original formed paidCode uses the distinct historical BinaryPVCompare.leLoop comparator and BinaryPVSelect.chooseCode. Their standard evaluator recurrence is the ordinary capped product. D2154 instead forms a **new concrete intrinsic Code for the identical numerical recurrence**, using G2036's actual lessCode and chooseT, whose primitive strict comparison and arbitrary-value selection have already been proved in the object calculus (D2098/D2122). This is not an unidentified FP name or a semantic axiom, and the original historical physical Q and packed-clock checker are unchanged. The object equivalence of the two distinct comparator/paidCode presentations has not been established.

The explicit cap term is

$$
\operatorname{cap}(B,v)=\mathsf{chooseT}(\mathsf{lessT}(B,v),B,v).
$$

cap_small and cap_large prove in actual source that it equals v if v≤B and B if B≤v. For the second case primitive equality is split out; the strict comparator gives the other branch. cap_bound and cap_lower prove exactly the lower-bound/upper-bound characterization of min. cap_mono and cap_nested prove the monotonicity and nested-cap identity directly using actual primitive total order, transitivity and antisymmetry.

cappedCode is formed from the literal notation recursion with constant one base, composed step cap(B,b*r), composed ceiling B, and both even/odd recursions consuming the actual paid binary carrier. In particular, capStep_exact and capBound_exact are actual Ax.term composition derivations. capGuard proves every physical step expression is ≤B from cap_bound, so capEven_canonical and capOdd_canonical discharge their actual notation recursion **guard premises**, not merely state the guarded axioms. capped_zero yields initial value one if 1≤B; capped_bound obtains ≤B directly from the notation axiom. capped_half proves for nonzero carrier q and its actual p=msp(q,1):

$$
\mathsf{cappedT}(q,b,B)=\operatorname{cap}(B,b\cdot\mathsf{cappedT}(p,b,B)).
$$

Actual parity split obtains even/odd cases, including excluding p=0 when q is positive even. Thus the recurrence is established inside the actual formal source; no uncapped exponentiation totality or reflection oracle.

## 2. Exact primitive arithmetic

The four statements addR_closed, addL_closed, mulR_closed, mulL_closed prove monotonicity in each printed primitive arithmetic argument using ordinary successor induction in the exact primitive-L open subfragment (source extension already translated into archived ordinary induction). For right argument monotonicity the successor step uses primitive discrete order: x≤y+1 implies x≤y or x=y+1. For left argument monotonicity induction is on the fixed second operand; addition uses predecessor/successor order transport, multiplication uses primitive recursive multiplication and both proved addition inequalities. Derived add_mono and mul_mono compare simultaneously both operands; these are available for the fresh-gate witness arithmetic in Z's parallel work.

cap_mul_inside proves the actual exact compatibility

$$
\operatorname{cap}(C,b\cdot\operatorname{cap}(C,x))
=\operatorname{cap}(C,b\cdot x).
$$

When x≤C, equality is direct. If C≤x, split b=0 (both zero) from b≥1. Both products then reach C by the newly proved primitive multiplication monotonicity. This handles the zero multiplier explicitly, not via an unjustified positivity cancellation.

## 3. Actual open PIND on the paid degree

Write K(q,b,B)=cappedT(q,b,B). It consumes |q| paid bits; no numerical iteration over q or uncapped power value.

- cappedMono_paid / archived_capMono derive by actual open PIND at arbitrary internal carrier q:
  $$
  1\le B\le D,\quad b\le a\quad\Longrightarrow\quad
  K(q,b,B)\le K(q,a,D).
  $$
  Base is the two actual capped bases one; step uses actual half recurrence, primitive multiplier monotonicity, and cap_mono.
- cappedNested_paid / archived_capNested derive, again using actual open PIND:
  $$
  1\le C\le B\quad\Longrightarrow\quad
  \operatorname{cap}(C,K(q,b,B))=K(q,b,C).
  $$
  The half step uses cap_nested, cap_mul_inside and the exact IH. The statement holds for arbitrary represented q and cap values, not a fixed external exponent and not a standard-only numeric recurrence.
- capAttainedLower_source derives from old attained cap T, host base a≥b, and larger ceiling B≥T≥1 that T≤K(q,a,B). capAttainedTransfer_source / archived_capAttainedTransfer derive the particularly concrete same-paid-degree transfer:
  $$
  K(q,b,T)=T,\quad 1\le S\le T,\quad b\le a
  \quad\Longrightarrow\quad K(q,a,S)=S.
  $$
  At cap T, original attainment and monotonicity force actual equality by the checked notation bound. Nested-cap identity then transfers attainment to any smaller elapsed cap S. This is a useful internal-to-internal special case, not yet the larger-elapsed wrapper degree transport.

## 4. Remaining exact clock proof

To obtain ROOT2151's full physical elapsed growth with internally represented degree d'=C(j+d+L+3), next derive object-level **paid carrier length invariance and addition/composition** for actual cappedT (and growth lower bound), with actual formed clockAdd/clockMul degree terms. This likely needs primitive length/shifting facts for actual rooted carrier constructors and product cancellation/growth where necessary. Then compose the exact measured wrapper bound and cap nesting. The actual ROOT2151 historical checkPackedClock is a packed rectangular one-hot row certificate; prove its local recurrence and final cap relation in the same source, then construct and prove accepted new packet. D2154 gives the needed object primitive min and monotonic clock arithmetic but does not assert that physical packet equivalence or full E/U/R transport. ROOT2151's actual historical packet proof remains standard Lean-level, and the true-universal transfer remains separate from bare ordinary PV₁. No independence theorem.

## 5. Verification

31 named D2154 Lean declarations report only propext and Quot.sound, no sorryAx. Full exact historical extraction retains D2146/D2138 source. Controls execute actual D2154 formed Code and original D2034 formed paidCode using the D2138 eager evaluator of identical original Code constructors. 350 varied base/cap/carrier cases agree with an independent simple saturated recurrence **and** the D2034 evaluator; 2,880 base/cap monotonicity cases, 980 nested cap cases, and 2,880 attained-cap transfer cases all pass (7,090 total). The actual elapsed 365 at degree 18 returns 365 in both formed presentations. These controls are not universal proof of their object equivalence or historical packet acceptance.

Replay from bounded-repro: `python research/atg/continuation/C2153_C2160/D2154/extract.py`, then pinned Lean 4.26.0 `lean /tmp/D2154-Object.lean`. No commits or pushes.
