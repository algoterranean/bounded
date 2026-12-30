# L1532 — Exact residual support reduction for finite-basis source keys, noncausal phase certificates, and uniform recursive normalization

## Scope and main advance

This addresses G1523/D1524's proof-specific finite-basis closure, without assuming the full atom of ROOT1519. Fix any actual singly generated nonstandard U-hull H=FP-hull(p) with an omitted legal raw anchor A. Under P≠NP such a starting hull exists by ordinary hard-key diagonalization. For an external finite basis, replace A by its finite tagged OR with all omitted basis keys as G1523, preserving H; write A for this replacement. Thus every basis type is either genuinely represented positive or has a true guarded FP witness transport to A. We show that arbitrary explicit nonlinear support cores on nonstandardly many copies of these types reduce **exactly** to one residual ordinary SAT key, including equality of relative coverage statuses. Repeated normalization of bounded explicit size gives uniform genuine witness maps even at nonstandard depth. With R1515's actual phase solver, support proof certificates need not be causally reconstructed at a key's first occurrence if they are already represented in the fixed hull and their soundness is not circular. This is a restricted source theorem and an honest obstruction to arbitrary finite-basis closure, not a general independence theorem or new complexity separation.

## L1532.1 Actual arbitrary support wrapper and residual raw key

Let B_1,...,B_k be the old legal raw marked basis words, k externally standard finite. Represent a source support instance by an explicit arbitrary raw CNF C(z_1,...,z_m,y), with m activation slots and additional ordinary Boolean control/witness variables y, and a represented type assignment tau(j)∈{1,...,k} for each slot. The number of slots and support variables may be nonstandard. Define actual original marked raw CNF F=Wrap(C,tau,B) to express:

    C(z,y) ∧ ∧_{j=1}^m (z_j=1 ⇒ Val(B_tau(j),w_j)).

Reserve disjoint raw variable namespaces for every original base witness block and support variables; guard every shifted base clause by ¬z_j. Include tautologies to enforce exact declared width where needed. This is a fixed uniform ordinary FP raw compiler and genuine witness transport, polynomial in explicit input and output lengths including unary variable names. It can be tagged by ordered tautological header or supplied with separately represented C,tau and checked by rebuilding the entire actual raw F. No unverified replacement of a raw key by another semantics. C need not be monotone, affine, 2CNF or a tractable decision relation; occurrence activation bits may obey arbitrary constraints.

Let b*∈{0,1}^k be the actual external finite truth mask of basis types in H, supported by a represented witness tuple for positive types and represented finite parameters/guards for genuine transports from omitted types to A. This finite data belongs to H (it need not be supplied in an actual native code). Construct residual R=Resid(C,tau,b*) as the ACTUAL support raw CNF C conjoined with unit clauses ¬z_j for every slot whose type is omitted. Retain declared widths and actual raw marker. R need not be easy to solve or to decide from b* alone.

Two exact genuine FP maps hold under fixed standard true universal guards checking the raw constructor identities, actual positive basis witnesses, omitted-type transports and their guard conditions:

* **Lift:** From any genuine R witness, copy its support/control bits to F and fill every active base slot by the already provided genuine witness of its positive type, with exact variable renaming. Omitted types never active. Inactive blocks arbitrary zeros. This yields a genuine marked F assignment. Even if m nonstandard, only the same external finite set of positive witness words is reused; the output is computed by ordinary FP in the explicit formula/tuple lengths. No collection of separately undisclosed witnesses.
* **Project-or-anchor:** From any genuine F witness, inspect its actual activation bits. If some active slot has omitted type, project the genuine marked base witness there and apply its actual guarded transport to A. Otherwise the support/control bits satisfy R, and direct projection is a genuine marked R witness. The branch and actual witness are validly emitted as a tagged OR proof of R OR A. Test all copied words and projections using the ordinary actual verifier as needed.

These are true universal implications on explicit raw data, so valid in H and U-extensions with those old parameters. They do not say any particular ambient F witness is represented: they state what any represented/extension witness would yield.

## L1532.2 Exact relative equivalence, not just sufficient coverage

Use R1466's witness-degree direction X≤Y iff U+Diag(H) entails that every actual Y witness yields a genuine X witness; lattice meet is real tagged OR. From §1,

    R ∧_L A ≤ F ≤ R,

so

    F ∧_L A = R ∧_L A.

These inequalities follow via the actual Lift and Project-or-anchor, not via a decision-equivalence claim. Since A omitted in H, F is represented positive iff R is represented positive: R witness lifts; F witness either exposes impossible A or projects R. Further,

    A≤F iff A≤R.

Forward follows from F≤R. Reverse uses Project-or-anchor; any F witness either yields A directly or yields R witness then the assumed R→A transport. This proves **exact equivalence of R1515 relative coverage statuses** for the actual pair F,R. No unresolved support residual can become covered merely because it is wrapped in nonstandard many copies of finite basis types, arbitrary nonlinear activation flags or extra genuine witnesses. Conversely an actual represented positive R or certified negative R suffices, without an oracle for arbitrary support satisfiability.

A more explicit raw normal form (even before fixing b*) is the **finite residual expansion**

    F ≡_L OR_{a∈{0,1}^k} [ Resid(C,tau,a) AND ∧_{i:a_i=1} B_i ].

This follows by the same actual maps: for any genuine F witness extract actual active-type vector a, support bits and one genuine assignment per active type, and tag corresponding branch. Conversely lift from a branch with all its selected basis assignments. The outer 2^k terms are a fixed external finite number even when m nonstandard; no full circuit unfolding or truth-table enumeration on m. This separates the newly generated witness degrees precisely into support-only residual keys plus the old finite basis. If all residual keys lie in the finite witness lattice or are already covered by A, so is F; but arbitrary C may contain all remaining source difficulty.

Sharp obstruction: even with k=1 and B_1 a fixed tautology, an arbitrary actual raw SAT core C(y) can be embedded as C'(z,y)=C(y) with optional activation z. The wrapper has a genuine C witness iff F has one; simple FP projection and zero-activation lift show same degree. Thus one fixed trivial basis with arbitrary support CNF covers unrestricted SAT, not a finite-degree theorem. More generally fixed finite k and repeated copies do not bound degrees unless the support residuals have a genuine FP decoder/retraction or represented certificate. This is why counting witness types or a low-dimensional mask alone cannot control arbitrary source complexity.

## L1532.3 Uniform nonstandard-depth peeling preserves exact residual coverage

The exact residual theorem composes along an explicit polynomially bounded recursive source normalization, not merely an externally finite sequence of lattice rewrites. Suppose there is a fixed old FP decoder D on (p,F) which either rejects (terminal core) or supplies a canonical Wrap(C,tau,B) description satisfying the guards of §1. Allow a fixed further raw normalization of R if it comes with true universal FP witness projection and section (e.g. pin simplification and exact width renaming). Require one fixed verified size/potential condition:

- every successful decoder step maps the current raw word F_i to a residual raw F_{i+1} of strictly smaller raw length; or a nonnegative represented potential ≤poly(|F_0|+|p|) decreases by one and all intermediate raw/assignment lengths are bounded by a fixed polynomial of the explicit original input.

The same external finite basis and genuine guard/witness parameters are reused in every step. This is a real source decoder requirement, not automatic from arbitrary ground proof syntax; merely lower nominal tensor rank does not suffice.

Define G=Core(p,F_0) by iterating exact decoding/residual normalization until terminal. Standard inputs terminate in polynomially many steps by the verified potential. The path of explicit raw words may be packed by one ordinary FP algorithm, total size polynomial in explicit input. For nonstandard inputs of H this is a represented word computed by exactly that fixed FP algorithm, not a countable or arbitrary witness bank. Now:

* A genuine F_0 witness can be projected along the path by an ordinary deterministic loop. At each successful wrapper inspect active types; if an omitted type is encountered, output actual A witness via its transport and stop. Otherwise project support and normalize to a genuine F_{i+1} witness. At termination obtain actual G witness. Each intermediate assignment is bounded by current raw width, not an unrepresented resource; the whole loop fixed polynomial in explicit input. Thus one actual universally guarded FP map witnesses G OR A from F_0.
* From a genuine G witness, use the stored explicit normalization path backwards. Apply each inverse raw normalization and the same finite basis tuple to lift to the preceding F_i. All intermediate witness sizes are bounded by their actual raw words, and only that same finite tuple reused. Total cost polynomial by the verified potential and length bounds. Thus one actual universally guarded FP map witnesses F_0 from G.

The standard algorithm correctness is ordinary finite induction on the explicit loop and gives true universal identities; in H we use those identities, not an unproved new induction scheme on existential satisfiability/Skolem replies. Consequently even when the actual path has nonstandard length,

    G ∧_L A ≤ F_0 ≤ G,
    F_0 ∧_L A = G ∧_L A,
    F_0 positive iff G positive, and A≤F_0 iff A≤G.

A genuine dynamic source class with arbitrarily nested supported wrappers, bounded explicit potential and terminal cores already covered by A is thereby fully relatively covered. This can include own-code-generated nested formulas and prior-history-dependent support data; no restriction to fixed externally finite tree depth. It does NOT magically certify arbitrary terminal cores. A succinct wrapper or proof-directed residual rewrite whose real computation creates superpolynomial raw words also lies outside the hypothesis. This is a concrete constructive closure condition stronger than repeating finite old degree expressions without checking actual witness transport.

## L1532.4 Represented certificates suffice without causal provider

There is a useful distinction from D1524/A1518's fixed efficient first-occurrence provider, which is necessary for their particular replay/self-specialization code but not for R1515's relative guard phase solver in a **fixed** singly generated H. With p and A fixed before source evaluation, let e(p,A),u(p,A) be R1515's one actual code and nonstandard unary degree. Let s be a total external interpretation on each complete pair (F,w) in H: pick a genuine passing old Q response if one exists in H, otherwise arbitrary represented default. Deterministic genuine first-terminal sign is fixed; separate YES witness choices may depend on the complete pair, so no formula-only cache. Such an s is a total map H→H and E mixing holds for it in actual pure Boolean semantics. It need not be an FP term or an internal solver. No assumption every pair passes Q.

Consider a finite ordinary ground E-collapse derivation evaluated under this actual expansion. It suffices that for every relevant actual Q formula leaf (possibly after D1513 cofactors), the exact raw key either falls directly into A-relative coverage or admits §1/§3 normalization whose final residual G is covered. In the latter case actual FP guard transports compose and R1515 supplies Q for every candidate at F, hence the chosen total s value passes; no collapse derivation can remain valid in this actual E expansion. Coverage of final G can be justified by a represented witness or represented proof-carrying certificate: e.g. a finite explicit ER refutation of the exact support residual, sound under the true universal checker, gives a guarded vacuous transport G→A (same argument as A1518). A represented proof of a more general transport also works. For a fixed ordinary PV proof of a conditional support witness existence, Herbrand can give FP selector from the actual guard/parameters, as in A1518; for fixed ordinary proof of guarded impossibility the corresponding EF/ER bounded proof certificate can be constructed under established translation interfaces. No ordinary PV general ER reflection or arbitrary SAT certificate search claimed.

Importantly, R1515 searches all fixed FP(p) parameter terms at its standard phases. **Existence of the represented witness/certificate/parameter tuple in H is enough**: by definition every element is some fixed FP term of p, which the phase solver eventually enumerates at a standard index. There is no requirement that the physical code compute the certificate from that key's immediately preceding source history, or that a single uniform causal provider be known. It may be chosen externally among represented words, or obtained by evaluating later actual term values under the fixed total s above. What may NOT be done is to derive its validity by assuming correctness of the very Q equation being justified (or some future unavailable Q) with no independent sound guard. Term-value dependence does not entail truth of Q. If certificate existence follows only on an already all-pass source branch, the desired countermodel would be circular and none of this solves it. This criterion separates the *availability* of a witness/certificate in a fixed hull from a proof-extraction algorithm's earlier-input restrictions, while keeping identical actual e,u and genuine physical records.

No algorithmic uniformity of the externally selected finite proof leaf certificates is needed, because this is a model argument, not an FP universal solver. The phase solver still requires all represented relevant negative leaves to have a true guard transport; that is the unproved source coverage target. A proof of ¬D could have actual Q terms outside the decoder class and entirely unresolved residuals. The present result does not derive arbitrary source coverage or conventional independence from P≠NP alone. It improves the model-builder's available mechanism: certify actual residual cores in H, not every copied witness wrapper and not necessarily at first occurrence.

## Verification

check.py exercises the actual canonical marked raw constructor, actual residual projection/section with varying nonlinear support clauses, independent checking by pinned C1201 raw verifier, and nested wrappers with exact assignment projection/lift. Finite controls do not model nonstandard length, cryptographic hardness, global E proof extraction, or the full native phase compiler. All true universal model applications are mathematical and inherit the previous actual native/checker interfaces. No commit/push.

Fresh finite controls: 768 actual residual instances, 8,240 actual projections, including 4,197 omitted-branch projections, 4,043 genuine residual sections, and 16 strictly decreasing nested raw residual steps with exact forward/backward witness normalization. Import of the inherited E1502 raw helper also runs its own previous fixture checks; these are not counted as L1532 results. Residual.lean checks the elementary implication/meet identity and composition of two residual steps (four declarations, no axioms). It is not a Lean mechanization of original native Q, the complete raw compiler or nonstandard model theorem.
