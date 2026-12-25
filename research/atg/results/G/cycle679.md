# G679 — Actual parser PIND root: constant-order finite equality transport and a genuine non-transportable induction boundary

This memo connects G671's proof-relative extension/rank transport to the actual R670 defining-only model and its explicit parser induction failure. The target remains G591/PI203 for genuine bare PV₁, not the defining-only approximation. All named functions and the frozen region below are those of the formed stream606 library. No extra native source or synthetic geometric control is used.

## 1. The exact zero-input parser invariant and its source provenance

Fix actual parameters e,p and raw=n=ans=al=0, and abbreviate actual term values

    R(y)=CnfRec606(e,p,0,0,0,0,y),
    I=CnfInit606(e,p,0,0,0,0).

(The latter notation uses the actual six fixed parser parameters; omitted dummy fields are expanded as in the formed library.) R670 checks the common even/odd step CnfRec606H0: it advances the parser only if 3|y|+2<n, else returns the previous recursive value z. At n=0 this guard is always false. The value bound BB(e,p) is independent of the notation-recursion argument. The actual literal bound R(y)≤BB(e,p) therefore makes the child guard true for the frozen proposed previous value. Consequently the actual guarded even/odd defining equations and genuine unchanged arithmetic/term-composition facts give the local universal zero-input identities

    R(2y+1)=R(y),    R(2y)=R(y)   (the legitimate even step y≠0,
                                 and y=0 by ordinary 2·0=0).

The genuine guarded base and packed initialization yield R(0)=I (retain the actual initialization bound/packing proof, as in the R670/E613 source audit; no arbitrary guard truth is inserted). None of these local equalities requires induction on the changed recursion value itself. They can be used as actual ground instances if their proper defining/arithmetic provenance is retained; direct authentic proved universal edge-root instances are another allowed presentation.

The actual open PIND instance is on the quantifier-free formula φ(y):=E(R(y),I), with parameters e,p. The base φ(0) and the implication φ(half(y))→φ(y) follow from these literal equations (including y=0), so the actual theorem

    ∀e,p,y  CnfRec606(e,p,0,0,0,0,y)=CnfInit606(e,p,0,0,0,0)         (P)

is obtained by open notation induction in the intended bare theory. This is R670's explicitly failed PIND instance. It is a genuine prior-proof consequence in the full universal closure, not a literal defining equation, nor a standard truth assertion inserted without proof. A complete PI203 proof-enumerated stage must eventually admit each required ground instance of (P). Finite local edge instances alone do not instantiate the uniform antecedent of PIND across all possible y.

## 2. Exact low-order finite-chain equality transport on actual clauses

There is a sharper geometry here than G663's generic proof-DAG path-height bound. Let y_0=0,y_1,...,y_h be a finite explicitly supplied actual binary-notation chain, each successor term obtained by one legitimate even or odd constructor. Retain R_i=R(y_i) and I among actual ground terms. Suppose the genuine base equality I=R_0 and the actual edge equalities R_i=R_(i+1) have literal F2 Macaulay identities

    1+E(I,R_0) ∈ A_(d_base),
    1+E(R_i,R_(i+1)) ∈ A_(d_i)

on the actual finite source package C (G591 notation; all original clause/multiplier provenance charged). These may come from source-ground local guard proofs, or simply from authentic already included edge/base positive root units. Their existence/order is a hypothesis about the explicit actual package; no claim that unexpanded arithmetic proofs have uniform order is made.

For three distinct syntactic named terms I,R_i,R_(i+1), set a=E(I,R_i), b=E(R_i,R_(i+1)), c=E(I,R_(i+1)). The actual full E597 transitivity encoding contains both clauses whose falsities are

    f₁=a b(1+c),    f₂=c b(1+a).

Their sum in the squarefree Boolean quotient is b(a+c). Hence the exact **literal difference identity** is

    a+c = f₁+f₂ + a(1+b)+c(1+b).                                   (1)

The two latter terms use the earlier proved edge-equality polynomial 1+b, multiplied by one atom. After substituting its actual source identity their union order is at most d_i+1; the first two actual clauses have support three. If terms literally coincide the corresponding equality/reflexivity trivial case is handled by the actual reflexivity unit or cancellation, without introducing a new equality premise.

Sum (1) over the chain i=0,...,h−1; all intermediate expressions E(I,R_i) cancel modulo two. Add the base identity 1+E(I,R_0). The result is the actual flattened coefficient certificate

    1+E(I,R_h) ∈ A_D,
    D=max(d_base,3,max_i(d_i+1)).                                  (2)

This order bound is independent of the **finite chain length**: it uses the two orientations of genuine equality transitivity to telescope differences instead of recursively multiplying accumulated intermediate unit proofs. Certificate construction charges the actual chain terms, two actual transitivity clauses per link and the source edge/base certificate lists. Each edge certificate is copied with two explicit single-atom multipliers; direct cancellation can only shrink the result. With actual positive base/edge theorem root units already admitted, d_base=d_i=1 and (2) has order≤3 for every finite such chain. This is a genuine local proof-geometry improvement, potentially useful across actual finite constructor paths. It holds on the literal full equality encoding and does not require an assumed bounded-width global proof DAG. If those edge proofs depend on omitted arithmetic/packing facts their actual source certificates must be included first, not silently assumed unit order.

But no finite chain of legitimate parent/child edges starting with y=0 reaches a nonstandard c. In R670's nonstandard arithmetic structure M, every finite standard number of binary constructors from 0 gives a standard numeral, whereas c and |c| are nonstandard. The equality-insertion order bound (2) therefore cannot yield (P) for arbitrary symbolic y by simply increasing the finite unrolling depth.

## 3. Stronger actual obstruction: induction root has NO defining-only ideal certificate at any order

Use R670's actual defining-only model M* with fresh nonstandard c, and choose e=p=y=c, raw=n=ans=al=0. The modification of CnfRec606 changes exactly the external frozen components with |y|>n+k for every standard k. Since |c| is nonstandard and n=0, R(c)=0 there, while the unchanged Init term I has nonzero conjunction/ok flags, hence I≠0 in M*. This is a fact about the explicitly constructed model, not a legitimate universal theorem R(c)=0 of bare PV.

Take any actual defining-only finite PI203-style ground stage containing these terms (and therefore the equality atom x=E(R(c),I)), with the actual genuine arithmetic-base constraints, literal prior-only formation equations and original Wshort bad-type roots that R670's model satisfies. Its Boolean valuation under M* has x=0 and satisfies every retained clause. This gives normalized evaluation dual λ_* at *every* order, with

    λ_*(1+x)=1.

By evaluation, every actual Macaulay column X^S f_c of that defining-only stage evaluates zero, regardless of its order. Therefore 1+x is outside even the FULL Boolean ideal of those clauses, not merely outside a low-order subspace. This remains true for every later actual defining-only extension satisfied by the same model (or the prior-only elementary extension construction R670 §5). Thus no finite source-ground derivation of the genuine PIND consequence (P) at y=c can be recovered from these defining-only constraints by any order increase, multiplier telescope, EF gate elimination or finite proof circuit normalization. Genuine induction-derived information is missing from the premises.

When (P) is authentically admitted in the proof-closed actual stage, its ground atomic root [x] contributes falsity polynomial 1+x at order1, hence every normalized rank dual of order≥1 on that enlarged stage forces λ(x)=1. The particular old defining-only evaluation cannot extend while preserving that moment, even at order1. This is exactly the type of proof-specific obstruction identified in G607 but now tied to a concrete genuine PIND theorem: it does **not** exclude other normalized duals or establish inconsistency of the complete genuine bad type. The false frozen-component model is eliminated, not all alternatives.

## 4. Exact interaction with G671 proof-relative extension transport

G671 requires a checked original-column identity for every added clause's substituted falsity polynomial. Here the added authentic induction-derived clause [x] uses an **original equality atom**, not a fresh auxiliary circuit gate. Any legitimate G671 substitution fixing existing variables has σ(1+x)=1+x. By §3 there is NO possible original-order bound D_g or literal identity for this added root on the defining-only source package. Treating x as a fresh auxiliary and replacing it by constant1 would change the projected old atom and remove a genuine defining-only valuation; it is not conservative extension elimination. Likewise a packed parser gate's standard truth in the intended interpretation does not authenticate the induction theorem in the modified model.

For an explicit patch-check diagnostic, impose R(c)=0 as an additional *hypothetical model-choice unit*, not a genuine bare theorem. Also include the genuine proved initialization disequality I≠0 if its actual packing provenance is retained. Let a=E(R(c),0), b=E(I,0), x=E(R(c),I). Patch, induction and packing roots require [a],[x],¬b. Actual transitivity includes [-a,-x,b] with falsity ax(1+b). If negation of b uses E597 gate n with asserted [n] and clause [-n,-b], then

    b = b(1+n)+nb,
    1+b = (1+b)(1+x)+x(1+b)(1+a)+ax(1+b).

Sum to obtain literal constant1 in order≤3 after expanding linear factors; all terms are actual root/gate/congruence column multiples under the stated provenance and extra patch hypothesis. This proves why that exact zero patch conflicts with authentic (P) and nonzero initialization. It is NOT a refutation of the original bad type, where the patch unit was never an allowed genuine assumption. Without independently authentic nonzero-initialization proof root or with a different encoding of that root, transport its actual proof before claiming the literal certificate.

## 5. Strategic conclusion

The actual finite-chain telescoping lemma improves equality-only source proof order transport (independent of finite notation length), but the defining-only R670 model proves a hard boundary for trying to replace genuine PIND by finite edge unrolling or any extension-rank certificate over those premises. The genuine universal theorem (P) has a tiny ground root once authenticated, just as G655 correctness roots can collapse rank; its source proof uses indispensable induction. A viable cofinal all-stage construction under P≠NP must satisfy all such genuine induction-derived roots as well as the original Wshort/validity bad type; no proof that other nonstandard interpretations can do so, or that (P) alone forces L₂, is given. No new numerical or synthetic control is claimed.
