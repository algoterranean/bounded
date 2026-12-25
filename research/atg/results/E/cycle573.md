# E573 — Literal diagnostic proofs for actual nonzero append-word equations

Loop 42. Dependencies PI215 nonzero relative-word equality fragment, L564 actual constructor/zero/length guards, G503 actual constructor equations, L524 congruence proof support, L548 choice supports, E485 genuine finite-ground refutation extraction. We give polynomial explicit inconsistency certificates for the relative-word fragment on actual ground terms, with literal Horn/EF conditions and actual root provenance. We also extract proved relative-key equality/disequality within a consistent connected component. This is a genuine finite proof/diagnostic result under recorded arithmetic identities; no claim about the entire PV bad-type stage, or ordinary evaluation of its bad generator, is made.

## 1. Actual constructor and length data; certificate convention

Use the ordinary PV binary constructors s_e(x)=2x+e (e=0,1), h(x)=floor(x/2), b(x) low bit, len(x) natural bit length, as in L564. For written word w=e_1...e_d define the abbreviation S_w(x)=s_(e_d)(...s_(e_1)(x)...); append order matters, last symbol is the outermost constructor. There is no new uninterpreted word function. Work with actual ground base term names u_1,...,u_n, each with authenticated nonzero assertion u_i!=0 in the current fragment/branch. They need not be free variables, standard, or distinct; if they have other actual defining constraints those remain outside this fragment and cannot be forgotten.

Use recorded actual append equations/disequations

    S_p(u_i)=S_q(u_j),     S_p(u_i)!=S_q(u_j),

with actual written words, all occurring subterms and ground truth provenance. In the fragment proof use the following ordinary genuine defining identities and their actual finite ground applications:

    h(s_e(t))=t,   b(s_e(t))=e,   0!=1;
    s_0(0)=0, s_1(0)=1, h(0)=0, b(0)=0;
    t!=0 -> len(s_e(t))=len(t)+1;

together with the ordinary natural addition identities (association of finite sums, evaluation of written numeral constants, additive cancellation, distinct unequal ordinary numerals). One may derive nonzeroness propagation from the actual h/b/zero equations as in L564, or use the proved genuine nonzero constructor implication with its actual instance. A nonzero base and these actual length increments prove

    len(S_w(u_i))=len(u_i)+|w|

by finite unrolling along the actual word prefixes, with all needed ground applications and arithmetic numeral equations recorded. Suffix cancellation and unequal-last-bit contradiction themselves do not require nonzero. Nonzero is essential for using length offsets; specifically the zero constructor chain s_0(0)=0 would invalidate that length argument.

There are two distinct proof settings. (i) A bare PV proof under the stated fragment assumptions may instantiate any of these fixed genuine PV theorems at newly written terms, charge their fixed deriving proofs, and use ordinary equality logic. (ii) A **literal finite ground CNF** proof can use only actual recorded term names, congruence clauses, instances and authenticated consequences in that finite package. In deriving relative root words below one may need composed terms or arithmetic side terms not originally enumerated. If absent, explicitly augment the finite package by these subterms and the indicated polynomially many genuine ground theorem/axiom instances with provenance, or supply their actual finite derivations from already retained material. The resulting literal proof concerns that charged completed package. We do not claim the smaller arbitrary preexisting stage already proves every missing instance, nor insert unverified arithmetic clauses into a purported proof of it. Bare-PV consequences using genuine additional instances still entail bare original proofs if combined with actual direct-type assumptions via PI203/E485, but the literal stage index/proof transport must respect the extra recorded syntax. All further genuine constraints of the full stage stay retained.

## 2. Normalize each positive equation by actual cancellation

For an asserted equality S_p(u_i)=S_q(u_j), compare the last symbols of the two words while both are nonempty.

* If the last symbols differ, use actual low-bit congruence on the two application terms and the genuine b(s_e(t))=e recorded identities. It derives 0=1, contradiction with the genuine numeral disequality.
* If the last symbols coincide, actual h-congruence and the two genuine half identities give equality of the preceding prefix terms. Repeat on the shortened words.

After all common terminal bits have been canceled, either the last-symbol clash already gives a contradiction, or at least one word is empty. The latter yields an actual normalized equation

    u_j = S_a(u_i)

for an actual remaining word a, or the opposite orientation; the empty word gives base equality. Orientation is chosen so the longer remaining side is the append side. Each successful cancel step is literal equality logic on actual terms, not cancellation of abstract equal-looking strings without an authenticated half equation. Conversely from the normalized equality derive the original equality by applying the canceled common suffix constructors using actual congruence and their literal syntactic term names. Thus edge normalization preserves actual equality constraints in this fragment and has polynomial proof size (linear many local cancellation/application steps in the word syntax).

Build a finite directed word-edge graph on the base names: edge i->j labeled a means u_j=S_a(u_i). It imposes the integer offset difference L_j−L_i=|a| on relative lengths of the actual nonzero bases (actual lengths themselves are natural). The offset arithmetic here is an **offline certificate description**; the actual proof uses only natural arithmetic equations described next.

## 3. Length-offset inconsistency yields an actual finite arithmetic proof

For each edge i->j with length d=|a| derive the actual equality

    len(u_j)=len(u_i)+d

from its normalized equation by actual len congruence and the retained nonzero length-increment proof for S_a(u_i). Each oriented traversal along an edge accumulates a nonnegative forward sum A or reverse sum B. Along a path from base r to base v, construct the actual natural equality

    len(u_v)+B = len(u_r)+A.                                  (1)

Induction starts with zero sums. On a forward edge of length d, substitute len(next)=len(current)+d and associate/commute the ordinary natural sums, yielding (1) with A increased by d. On a reverse edge substitute len(current)=len(next)+d, yielding (1) with B increased by d. All A,B are ordinary explicit nonnegative numeral sums of edge lengths; normalize them by their actual finite numeral arithmetic. No negative length or nonstandard numerical assignment occurs in the proof.

Assign length offsets by any spanning forest in the undirected word-edge graph. If a non-tree edge demands an inconsistent offset, its fundamental closed walk has forward/reverse sums A!=B (as ordinary integers). Use (1) on that actual walk at its start base r, giving len(u_r)+B=len(u_r)+A. The genuine natural addition cancellation instance implies A=B, contradicting the authenticated disequality of the two distinct explicit numeral constants. Equivalently compare two paths to a common target using cross addition and cancellation. This is a genuine finite proof of inconsistency under the actual fragment assumptions; it is not a standard numerical computation of the unknown u_r. The fundamental-cycle certificate uses at most n+1 edge occurrences (or choose a simple cycle if desired), plus their actual nonzero/length proofs and ordinary addition identities.

For a literal ground EF proof, include the actual length/addition subterms, actual function congruence and the fixed PV cancellation implication at the displayed terms, with its genuine theorem proof. Edges' recorded length equations are derived under their actual branch/nonzero requirements; no cancellation rule is assumed from the uninterpreted equality skeleton alone. In a fully charged ground package these are polynomially many actual substitutions and elementary propositional/equality inference steps.

## 4. Consistent offsets: derive relative words from a minimum-offset base

Assume the ordinary offline offset system is consistent (every edge difference holds). In each connected component choose one base r of minimum offset, adjusting its offset to zero. For each node v in that component the relative offset d_v is nonnegative. Choose a spanning tree, rooted at r. We compute a candidate word a_v of length d_v and its actual equality proof

    u_v = S_(a_v)(u_r).                                      (2)

Start with a_r empty. Suppose (2) proved at i and traverse an edge to j.

* If the actual equation is u_j=S_t(u_i), congruence on the actual constructors in t and the established equality at i derive u_j=S_(a_i t)(u_r). The concatenation here is the literal syntactic nesting identity for the expanded constructor terms. Set a_j=a_i t; offset consistency gives its correct length.
* If the edge equation is u_i=S_t(u_j), combine it with (2) to obtain S_(a_i)(u_r)=S_t(u_j). The ordinary offset relation says |a_i|=d_i>=|t| because d_j>=0. Cancel their last bits with the actual half identities as in §2. If a clash occurs, produce the same actual bit contradiction. Otherwise a_i ends in t, and the cancellation yields S_b(u_r)=u_j where a_i=b t. Set a_j=b (correct length d_j). This is an actual equality proof, not selection of a numerical predecessor of u_i.

If these tree proofs succeed, check every non-tree edge u_j=S_t(u_i). The already-derived equalities and actual congruence give S_(a_j)(u_r)=S_(a_i t)(u_r). The words have equal lengths by offset consistency. If they differ, cancelling their common terminal bits leads to a differing last bit and actual contradiction. If equal, the normalized edge already holds by the path proofs. Thus every relative-suffix inconsistency found by the spanning-tree algorithm has an explicit actual proof using the tree path(s) and the one checked edge. A tree traversal clash uses one root-to-parent path plus its edge.

The particular choice of minimum-offset base matters: it ensures a reversed edge never requires removing more bits than currently known relative suffix. Offset consistency alone does not guarantee suffix consistency, and we explicitly test each actual suffix comparison. Apart from the length-offset conflict proof, the equality propagation itself uses constructor/half/bit identities only, not the assignment of base lengths to actual standard values.

## 5. Disequality checks and genuine proved relative-key compression

For a recorded disequation S_p(u_i)!=S_q(u_j) within one connected component with successful tree proofs, expand both sides by their actual equalities (2) and actual constructor congruence to S_(a_i p)(u_r) and S_(a_j q)(u_r). If the two resulting literal words are identical, actual equality follows and contradicts the recorded disequality. That is the third kind of diagnostic (after bit and length-offset failures). If distinct, the fragment does not become contradictory from this equation. In fact we can give a genuine proof of the corresponding disequality:

* if relative words have equal length and differ, assume their equality and derive the actual half/bit contradiction;
* if lengths differ, assume equality, use the actual nonzero length-increment relations from the common root to derive equal naturals len(u_r)+d and len(u_r)+d' with d!=d', then actual cancellation and ordinary numeral disequality contradict it.

The same argument applies to **every two actual named append terms** in one successful component, not merely supplied disequations. Denote their relative-word signatures by (component root, literal relative word). Within a component, identical signatures give actual proved equality, distinct relative words give actual proved disequality. These are genuine derivations conditional on the stated nonzero/edge assumptions. Across different components the fragment proof does not assert equality or disequality: other actual constraints may relate their bases. If an actual positive equation joined the two components it would already have been an edge. A disequation across components does not generate a local contradiction by the present method.

This provides more than a numerical fragment solution: within each connected component, all named constructor keys can be grouped or proved distinct **by actual ground derivations without assigning standard base values**. For an actual function application whose arguments are among these named append terms, same-component equal relative signatures give actual equal argument components; if at least one key component has proved different relative word in the same component, that pair's congruence antecedent is actually impossible. L524's authenticated anchored/conditional pair reduction can then replace those congruence tests or aggregate equal keys. No simplification for unproved cross-component pairs is licensed, and other actual ground axioms/defining operations/no-witness roots must remain. If edge/positivity information was obtained only under a chosen row guard, all these derived equalities/disequalities and subsequent pruning are conditional on that guard (L556), not unconditional facts.

## 6. Polynomial footprint and literal proof extraction

Charge S as the explicit base term, word, equation/disequation syntax, structural clauses/provenance and any verified premise proof records. Total normalized edge-word length is at most the total original word length. Along simple spanning-tree paths, absolute offset differences and all relative suffix lengths are at most this total. Non-tree edge checks and named disequality expansions concatenate at most another charged original word/edge label, so all constructed words have polynomial length (indeed O(S) bits per word with this simple representation). The rooted term u_r itself is charged; expanding S_w(u_r) writes only the constructor chain and one copy of the base term. There are polynomially many such words (one per base, checked edge and actual named comparison), and their prefix nodes/half and bit calls/length and addition side terms can all be written explicitly with polynomial total syntax. If desired compare all pairs of named terms within a component; the number of such pairs is polynomial in the charged named list.

For each diagnostic listed above the proof writer performs only explicit local steps:

1. cancellation/bit clash per canceled or differing actual terminal bit;
2. actual length-increment proof per required prefix and natural addition identity per cycle edge;
3. constructor congruence/cancellation along a spanning-tree path and on the one offending non-tree equation, or the two base-relative path proofs for a forced-equal disequation;
4. genuine equality transitivity, actual distinct-numeral contradictions and ordinary finite propositional implication/discharge of branch assumptions.

These operations have polynomial written proof cost in the charged syntax and required ground arithmetic instances, keeping shared derivations as DAG lines. One can provide all completed-package transitivity/congruence clauses explicitly; their usual cubic/polynomial charge in the number of named terms is still polynomial. No polynomial bound on an ambient arbitrary quantified proof, or on a dovetail index at which all added genuine instances appear, is claimed.

**Diagnostic theorem.** In the stated nonzero append fragment, each failure of the relative-offset/suffix/disequality consistency algorithm has a deterministic polynomial-size bare-PV proof of contradiction from the indicated actual fragment assumptions, with fixed genuine constructor/addition theorem instances. If those required instances, named terms and proof provenance are explicitly retained or authenticated in a finite ground package, the same certificate yields a polynomial literal propositional EF refutation of its actual equality/atom encoding under the relevant branch assumptions. The lift from equality-logic steps to literal E variables uses the actual transitivity/congruence clauses and recorded arithmetic root assertions, as in L524/E485. Conversely a literal proof cannot assume a missing arithmetic instance just because it is true in standard arithmetic; augment or supply its genuine derivation first. Bare proof of an actual inconsistency survives additional genuine stage constraints, but passing this fragment test does not establish their satisfiability.

For support accounting, a local suffix clash uses one original equation. An offset cycle uses its actual cycle edges (at most O(n)) and needed nonzero/length proofs. A relative-word/non-tree clash or forced-equal disequation uses at most two root paths (each <=n−1 tree edges), the offending equation/disequation, and relevant nonzero/arithmetic data. It need not assert every other original equation or every other no-witness root in the stage. If proving relative disequality from unequal length, charge the common root nonzero proof explicitly. These are literal dependency-support bounds, not claims that those edge sets are cardinality-minimal or that every actual premise has a small support.

## 7. Transfer to actual activation conflict supports

Suppose the actual L540/L548 encoding and a supplied consistent set B of selected row indicators derives the needed positive/negative equation assumptions, nonzero facts and any additional authenticated facts used by a diagnostic. Collect only the actual row assumptions supporting those proof premises, and preserve original no-witness root tags in all arithmetic/axiom derivations. Then compose the actual finite diagnostic refutation with those premise proofs. Discharge the selected row literals to derive the genuine forbidden combination not all_(r in B) selected(r). This is a **sound finite conflict certificate** under the actual row interpretation. In particular a relative path diagnostic whose used equations each have support <=k and whose required nonzero/auxiliary premise proofs have explicitly charged supports has a union of at most O(n k + total used auxiliary supports) rows (duplicates removed). This is a bound on a particular recorded conflict support, not a uniform global support cap.

To fit **L548's literal Horn** support archive specifically, use actual Horn proofs of those premises and actual Horn-representable local diagnostic steps. Suffix cancellation uses only positive equality congruence/transitivity and negative-head contradiction (0!=1); length-offset arithmetic can also use authenticated Horn instances for equality addition identities/cancellation and the needed positive length equations. However a bare genuine nonzero-guard length implication is a positive disjunction, and negative equality branch assumptions or required activation choices must be charged properly (L564). If deriving length increments or arithmetic facts used non-Horn branch proofs, do not silently call the resulting conflict a Horn derivation in the old H. It is still an actual literal EF/first-order conditional proof after charging the real instances, usable in a finite negative conflict proof with the appropriate proof-local extraction/trace convention (E549/E541); or add genuinely authenticated necessary Horn consequences with their explicit proof provenance and then recheck literal Horn support conditions. L548's full completeness theorem requires its actual checked Horn archive on the final retained package, not arbitrary semantically sound conflict sets. For negative extraction alone a supplied sound conflict proof of matching rows suffices, with its actual original no-witness dependencies traced or checked as appropriate.

Thus the actual constructor fragment can genuinely reduce uncertainty in some equality keys and generate proof-supported forbidden row combinations, rather than merely propose standard arithmetic values for nonstandard unknown bases. It does not prove an all-stage satisfiability invariant, full PV fragment completeness after other arbitrary operations/facts, any small global support cap, or original bare PV₁ nonproof. Original fixed quadratic L₂ is not full P≠NP.
