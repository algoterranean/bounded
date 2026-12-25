# L752 — Arithmetic-initial cuts force native trace correctness, and a precise horizon barrier

This concerns the original marked native fixed inclusive quadratic (Q(n)=(n+2)^2), not PI218's all-degree formulation. Dependencies: L596 (base arithmetic), Z32a (flat original bounded tests and actual Run), D616 and the independently reviewed Cycle618 comparison, L732/Z737 (standard versus proof-relative refuters), L4 (polynomial horizon, PB). The new point is that one need not assume the *expanded LPV* embedding of the proposed bad model into elementary standard arithmetic. An **initial embedding of its arithmetic reduct alone** is enough to force all exact native checks; a separate general guard-total recursion argument explains why such a model-building route is restrictive. No assertion that a genuine PV model admits such an embedding.

## 1. Hypotheses on the arithmetic embedding

Let (N) be elementarily equivalent to the standard natural-number structure with the genuine arithmetic signature (0,S,+,\times,\le,\#,|\cdot|,\operatorname{msp}), and use its canonical standard FP expansion when needed. Such an expansion exists because each fixed standard FP algorithm has an ordinary first-order arithmetic graph with unique output in true arithmetic; interpreting those graphs in N gives an expansion elementarily equivalent to the standard canonical FP structure. Let (M\models PV_1) in the authentic L596/L692 vocabulary. Assume an embedding of the **arithmetic reduct** of (M) into the arithmetic reduct of (N), whose image (I) is downward closed for numerical order. Identify (M)'s domain with (I). Thus (I) is closed under the displayed arithmetic functions, including smash, with inherited order. No condition is imposed on the interpretations of additional LPV functions beyond actual (PV_1).

Every formula with only numerical bounded quantifiers and terms of the arithmetic reduct is absolute between (I) and (N): for any parameters of (I), every bound term evaluates to the same element of (I); all elements below it lie in (I), and a syntax induction handles the Boolean connectives and bounded quantifiers. Sharply bounded formulas are included. Also, for each fixed ordinary polynomial (p), every element of (N) of binary length at most (p(|a_1|,\ldots,|a_m|)) for parameters (a_i\in I) belongs to (I). Indeed a fixed term obtained from a sum of the parameters plus a sufficiently large standard constant by finitely many self-smashes strictly majorizes the polynomial in bit length, as verified standardly and transferred to (N). An element of shorter length is numerically below that term. This uses standard-finite compositions only; no variable exponent or closure under arbitrary powers.

## 2. Original native predicates are forced across the arithmetic embedding

Write (G(p),P(e,p,z),D(e,p,z)) for the actual translated Good, complete native Trace through (T=Q(n)), and Succ tests of Z32a/L22 (with actual static width certificate, true work origins, frozen halts, inclusive last update and verification of its own emitted assignment). These are arithmetic sharply bounded tests: their bits can be spelled out in base arithmetic by the low-parity equality
$$
  \operatorname{Bit}(x,i)\quad\Longleftrightarrow\quad
  \operatorname{msp}(x,i)=S(2\operatorname{msp}(x,S i)).
$$
The genuine bits agree with the bit-checker in Z32a by the base MSP axiom and E605's actual bit comparison. Any original index bounds depending on earlier indices are dominated by fixed length polynomials, retained as guards, using the majorants of Z32a. Validity (V(e)) likewise is the exact bounded raw syntax test on all 36 rows per state, not an uninterpreted predicate. These rewritten tests are absolute by §1. The original predicate uses no genuinely unbounded string test as part of this supplied-data matrix.

If the absolute Good test is false, both witness predicates are false. For each Good pair with (e,p) in I², (N) has its actual canonical complete quadratic trace (z) of bit length bounded by one fixed polynomial in (|e|+|p|+2); standardly this holds by actual fixed-Q simulation and the explicit Z32a field/certificate bounds. Elementary transfer gives (z) in (N), and §1 gives (z\in I). Consequently the actual supplied trace test (P(e,p,z)), and its (D(e,p,z)) and (G(p)) values, hold identically in the two arithmetic structures. The Z32a/D616 reviewed universal trace comparison says in (M) that the actual canonical Run satisfies Trace and any two supplied traces give the same success bit, and Cycle618 proves
$$
    B(e,p) \;:\!\Longleftrightarrow\; Wshort606(e,p)=1
       \;\Longleftrightarrow\; G(p)\land\neg D(e,p,Run(e,p)).
$$
Apply this in (M) to the imported (z). Hence (B(e,p)) in (M) is **exactly** the true native bounded-check value at ((e,p)) in (N). The same conclusion for (ValidShort606(e)=1) follows from Cycle618's actual Valid equivalence and its arithmetic absolute syntax test. This does NOT require all auxiliary PV guarded recursions to be canonical on arbitrary failed guards.

## 3. Exact initial-cut horizon obstruction

Let PB be the standard fixed-horizon condition of L4, with valid-code guard (invalid codes have the genuine fixed default):
$$
  \exists k\in\mathbb N_{\ge1}\ \forall e\,
     [V(e)\to\exists p\ (|p|\le(|e|+2)^k\land B(e,p))].
$$
If PB holds, transfer the true sentence for its fixed (k) to the canonical elementary standard expansion of (N) (or substitute the arithmetic native trace formulas). For valid (c\in I), it provides (p\) of that length in (N), thus (p\in I) by §1 and (B(c,p)) in (M) by §2. In particular, **no genuine PV bad-type model can have a numerical initial arithmetic embedding as above if PB holds**, even if its proposed extra functions are deliberately noncanonical. A standard total FP refuter entails PB by its fixed polynomial output length; but PB may hold without a refuter, and existence of a standard refuter does not imply bare PV proof of correctness. The result is stronger than merely forbidding an expanded LPV substructure in an elementary standard model.

Conversely if PB fails, L4's compactness argument gives an elementary standard FP expansion (N\) with one valid (c) such that every ordinary fixed length polynomial in (|c|) misses all native failures. To be explicit, impose for each ordinary (k\) the formula \(\forall p (|p|\le(|c|+2)^k\to\neg B(c,p))\) and (V(c)); finite satisfiability is precisely failure of PB. Take the cut (I=\{x\in N:\exists k\text{ ordinary}, |x|\le(|c|+2)^k\}\). It is numerically downward closed and closed under all genuine canonical fixed FP operations (their polynomial standard length bounds transfer; finite compositions only). All authentic universal U of L692 descend to its full canonical substructure, hence (I\models PV_1\) and (I\models V(c)\land\forall p\neg B(c,p)). The arithmetic inclusion is initial. Thus, without assuming P≠NP,
$$
 \neg PB\quad\Longleftrightarrow\quad
 \text{a genuine PV bad model exists with a numerical initial embedding of its arithmetic reduct into elementary standard arithmetic}.
$$
The converse construction is the existing polynomial-cut principle of L4; the necessity for an embedding of the arithmetic reduct alone is the additional obstruction supplied by §2. This cleanly identifies why working exclusively with such arithmetic cuts cannot bypass the semantic horizon requirement. Under PB, any successful proof-sensitive bare model must already have a non-initial arithmetic embedding (if any standard elementary arithmetic embedding exists), not merely change a name in an otherwise initial arithmetic cut. No derivation of either PB or its negation from P≠NP.

## 4. General guard-total L596 recursion uniqueness on arithmetic initial cuts

A separate result for a specified prior-only finite family of authentic formation codes: suppose the canonical interpretation in (N) of every recursion in that family is **guard-total** (base proposal and all actual step proposals along canonical values satisfy the corresponding bounds), and all used earlier symbols are either arithmetic functions or recursively in the same family. Then every such symbol agrees pointwise in (M) and (N\) on input tuples from (I), even though an embedding of LPV was not assumed.

Induct externally on the finite formation family. Base arithmetic and compositions agree. For a bounded notation recursion (f(a,y)), fix (a,y_0\in I). In (N), put (\ell=|y_0|). Its canonical ancestor sequence is (u_i=\lfloor y_0/2^{\ell-i}\rfloor) for (0\le i\le\ell) (nonstandard internal sequence), and (v_i=f^N(a,u_i)). Thus (u_0=0,u_\ell=y_0) and each next (u_i) is a legitimate even/odd child of the preceding node, including first odd child when nonzero. Fixed-polynomial FP bounds supply one width (w\) sufficient to encode all (u_i,v_i), with (w,\ell\) polynomial in lengths of (a,y_0). In standard arithmetic pack two little-endian arrays (P,V) of (ell+1) fixed-width fields and choose (K=2^w). Existence, exact field/ancestor identities, and fixed-polynomial bit-length bounds of (P,V,K) are first-order claims valid standardly, uniform in fixed formation and inputs; transfer to (N) and use §1 to obtain these parameters in (I). This does not assume that (M) itself uses a canonical packer.

For any word (C) and index (i), let the base-open field test
$$
 E(C,i,x)\;:\!\Longleftrightarrow\;
 \operatorname{msp}(C,wi)=K\operatorname{msp}(C,w(i+1))+x .
$$
For (0\le i\le\ell), cancellation in (N) gives the unique value of the corresponding field in (P,V). In (M) apply its genuine open PIND to the formula in variable (y)
$$
  [, |y|\le\ell\land E(P,|y|,y),]\ \to\ E(V,|y|,f(a,y)).
$$
Base: by canonical guard-totality and agreement of earlier symbols, the actual base equation of (M) holds and gives (v_0). Step: if the antecedent for a positive child (t) is true, its base arithmetic says it is exactly the recorded ancestor at depth (|t|); its half (u) is the recorded predecessor at depth (|u|=|t|-1). By the inductive premise, field uniqueness gives (f^M(a,u)=v_{|u|}). Earlier functions agree on these inputs by the external formation induction. Canonical guard-totality ensures the relevant actual bound guard is true in (M), so its literal child equation forces (f^M(a,t)=v_{|t|}). If the child antecedent is false the step is vacuous. Thus base and every PIND step hold in (M), and PIND forces the formula at (y_0); the field test yields (f^M(a,y_0)=f^N(a,y_0)).

No induction on externally enumerated nonstandard depths: the coded canonical history is a *parameter* and comparison is one actual open PIND in (M). A recursion with a canonical overflowing proposal need not obey this argument, and arbitrary literal guarded equations can underdetermine values there. That is why §2 uses the genuine native supplied-data theorems rather than asserting that all source symbols are pointwise canonical.

## 5. Scope

A standard canonical **full-domain** arithmetic reduct is a special case; under standard truth of L₂ it cannot become a genuine bad PV model through extra-symbol reinterpretation. The horizon result also rules out arbitrary downward closed arithmetic-cut reinterpretations under PB, even with no certified selector. It does not establish that all PV structures embed into true arithmetic, that arbitrary substructures are initial, that bare PV proves PB, or that P≠NP alone entails nonproof of the original quadratic statement. The new route must modify the arithmetic interface itself when PB holds, rather than repair only finite named-function quotient values.
