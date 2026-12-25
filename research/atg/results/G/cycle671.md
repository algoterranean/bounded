# G671 — Proof-relative extension elimination and exact truncated-moment obstruction

This memo gives an actual proof-geometry transport principle for the Macaulay order used by G591/G655 and the source-proof provenance discipline of G663. It is abstract algebraic proof theory, not another native source construction. The proposed transport is conditional on explicit literal certificates in the original actual stage; neither those uniform certificates nor the cofinal rank theorem under P≠NP is asserted.

## 1. Setting and notation

Let C be an explicit original finite CNF, with variable set X and literal clause-falsity polynomials f_c in the F2 squarefree Boolean quotient R_X. Define A_D(C) as the span of literal columns X^S f_c with |S∪vars(c)|≤D, as in G591. A normalized order-D dual is a functional λ on monomials of degree≤D with λ(1)=1 and λ(A_D(C))=0. All clauses have actual IDs and provenance.

Let C⁺ extend C by fresh variables Z and extra **literal clauses** G. These may be actual conservative definitions of proof-circuit gates; in the general theorem they may also be authenticated added constraints for which explicit original-source identities are supplied. All original clauses/variables remain. Put a polynomial p_z(X) in place of each fresh variable z, leaving X unchanged, defining Boolean substitution σ:R_(X,Z)→R_X. Over F2 the substitution is a ring homomorphism in the Boolean quotient (any multilinear polynomial is idempotent). Importantly, p_z need not be the globally exact raw Boolean function of the extension wire if one has actual proof-relative certificates as below.

## 2. Exact literal extension-transport theorem

Fix k and let d≥1 bound degrees of every p_z (old variables have degree one). For each **added** clause g∈G with literal support size r_g≤k, suppose we have an explicit identity in the original Boolean quotient

    σ(f_g) = Σ_(c,T) α_(c,T) X^T f_c,                               (1)

using genuine original clause IDs and union order≤D_g for every summand. Zero identity is allowed (D_g=0). This premise is a literal proof certificate, not semantic equivalence, not a guess that gate values on a standard source can substitute into symbolic c, and not a requirement to prove new unbounded global identities. G663's flattened source-proof calculus can supply such a certificate when its actual provenance and support bounds are available.

Set

    D = max(d k, max_(g∈G, r_g≤k){D_g + d(k−r_g)}).

Then every order-k literal Macaulay refutation of C⁺ transports by explicit substitution and (1) to an order-D literal Macaulay refutation of C. Equivalently, any normalized order-D dual λ of C induces a normalized order-k dual λ⁺ of C⁺ by

    λ⁺(M)=λ(σ(M))    for squarefree monomials M of degree≤k.

Proof. The substitution is defined on all such monomials and has degree≤dk, so the functional is defined and normalized. Consider an actual column XZ^S f_c with |S∪vars(c)|≤k, where XZ^S means the product of variables indexed by S from X∪Z. In the Boolean quotient, if a multiplier contains an internal positive-literal variable of c it makes the column zero; an internal negative-literal variable is redundant by idempotence; tautological clauses give zero. Thus restrict to S disjoint from its r clause variables, |S|≤k−r. If c was original, its falsity polynomial is unchanged and each monomial in σ(XZ^S) has degree≤d(k−r). Multiplying by f_c gives original union order at most r+d(k−r)≤dk. If c was added, use (1) and multiply by σ(XZ^S); each original term increases union support by at most d(k−r_g). Thus σ of every actual extended column belongs to A_D(C). Applying λ gives zero; alternatively applying σ to a supplied constant-1 derivation gives a literal constant-1 derivation in A_D(C). This proves both forms.

A sharper data-dependent budget is possible: define Δ_j as maximum degree of σ(M) for squarefree monomials M of ≤j extended variables (specific actual multipliers can further refine it). Replace dk above by max_(0≤r≤k)(r+Δ_(k−r)) and d(k−r_g) by Δ_(k−r_g). The r=0 term includes the domain degree requirement Δ_k. This accounts for cancellations/repeated support in actual expanded products.

All operations are exact polynomial substitution in the Boolean quotient. A charged checker can expand each actual column and certified identity, reduce powers and verify coefficient cancellation; expansion may grow with the number/degree/support of replacement polynomials. At fixed degree and fixed actual orders the squarefree coefficient spaces are polynomial-size in the original variable count, but no uniform feasible extraction of the replacement polynomials or their proof provenance is asserted.

**Exact definitional case.** For pure acyclic Boolean gate extensions take p_z to be their actual inlined Boolean functions. Every gate definition then satisfies σ(f_g)=0 identically, so no original nonzero proof certificate is needed. If all such gate polynomials have degree≤d, fixed order k lifts from original order dk. For bounded fan-in Boolean circuits, fixed multiplicative depth yields a degree bound by repeated multiplication (e.g. 2^h for binary multiplication depth h; NOT and XOR do not increase max degree). This is an exact shallow-extension transport, not a claim that all proof circuits have bounded depth or algebraic degree.

**Converse:** because C and all original variables remain, any normalized order-k dual of C⁺ restricts to one of C. Hence if the above transport has a uniform fixed D(k) across a cofinal sequence of actual nested stages and their extensions, the G591 cofinal rank separator criterion is equivalent on the two encodings. The direct proof-sensitive implication only needs the appropriate direction: original rank separator at sufficiently high order prevents a low-order extended refutation. Actual semantic SAT-equivalence alone does not imply this uniform-order transport.

## 3. Connection to G655/G663 authenticated theorem-root provenance

A proof-closed stage can insert an actual bare-proved correctness root V(c)→W(c,r(c)), giving G655's order-three literal refutation with the type roots. To use rank bounds on a smaller original stage, the extension theorem identifies the precise missing requirement: replace any fresh proof gates by low-degree polynomials (possibly modulo actual original constraints), and prove each substituted added-clause falsity, including the actual asserted theorem root that is not itself a mere defining gate, by original-source order D_g identities. G663's multiplier-path geometry is a concrete source-proof mechanism for supplying them from literal ground proof circuits. A theorem root is not declared to have identity (1) merely because it was authenticated by a quantified proof; its actual source derivation must be transported and charged.

In particular, if only a high-degree globally exact gate substitution is known, one can sometimes lower its degree **modulo the actual original constraints** by choosing other p_z. Our theorem permits that exactly when the stated literal gate-clause/correctness-root certificates exist. Equality or gate equivalence on all standard source inputs is insufficient, and even equality on all genuine Boolean models of one stage does not give a uniform Macaulay certificate order by itself (full finite ideal membership only gives a stage-size order bound). The distinction is proof-sensitive and matters for the cofinal fixed-order endpoint.

The theorem does not automatically eliminate G623's arbitrary class-label quotient coordinates: these are not uniquely determined definitional gate values of the original equality atoms; explicit replacement and certificate transport is required there too. Nor does an old low-order dual have to survive arbitrary later stage additions, as G607 showed directly.

## 4. Exact obstruction to canonical recovery of higher gate moments

Let S be the nonempty set of Boolean satisfying valuations of any fixed original CNF C. Let V be the vector space over F2 of all functions on S (equivalently the full Boolean polynomial space restricted to S), and V_r the subspace spanned by monomials of degree≤r restricted to S, including 1. A normalized full functional is any λ:V→F2 with λ(1)=1; it represents a parity-weighted distribution on genuine original satisfying assignments. Such functionals annihilate every actual original clause multiple.

Suppose a definitional extension wire is the function f on S with f∉V_r. Then exact recovery of its first gate moment from only the base order-r moments is impossible **even by a nonlinear recovery rule**, if recovery must agree with the full extension of every normalized full functional. Indeed finite-dimensional linear separation gives η:V→F2 with η|_(V_r)=0 and η(f)=1. Choose any normalized λ₀ (e.g. actual satisfying evaluation); λ₁=λ₀+η is also normalized because η(1)=0. They agree on all base moments through order r, but their moments of the true extended gate differ by one. The exact full extensions (compose with evaluation of genuine gate functions on each satisfying assignment) are valid and disagree; hence no function of the truncated base moment vector supplies the required gate value simultaneously for both.

This obstruction applies already to the first moment of one gate, and is genuinely relative to the original feasible valuation set S, not merely raw polynomial degree. Conversely if the gate lies in V_r, its moment for a full normalized functional is determined linearly by base degree-r moments; but using it in a truncated dual transport still needs finite bounded-order certificates as in §2. Set S empty makes the full-functional obstruction vacuous. The result does NOT assert that a particular truncated dual has no extension; it excludes a canonical exact lift that agrees with every possible full functional. It also does not exclude a nonlinear reconstruction on individual Boolean valuations alone (degree-one moments already specify an individual valuation).

G663's actual native Valid raw-bit function has unbounded degree on its explicit code field subcube, motivating this obstruction to universal fixed-order exact substitution before constraints. On a proof-specific feasible ground stage Valid(c) may already be forced true by an actual type root, and the **relative** degree can be smaller; no bound on that symbolic relative degree is inferred from raw input complexity.

## 5. Endpoint interpretation

If uniform proof-relative low-degree replacements and literal certificate order bounds held for the concrete source/provenance gate expansions of every relevant actual ground stage, this theorem would transport their fixed-order dual/rank geometry without assuming arbitrary extension variables preserve degree. The exact necessary local work is to prove replacement identities in the retained source constraints, not simply to count extension gates or use external proof authentication as a zero-cost lemma. No such uniform replacement/certificate bound is established from P≠NP here, nor a cofinal original fixed L₂ nonproof. This is a concrete proof-relative transport lemma and a precise marginal information-loss obstruction; no toy examples or additional source fixtures.
