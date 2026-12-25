# L1025 — Genuine promise-relative negative certificates and anchor-preserving extensions without ANGC or full-U preservation

Dependencies L902/L909/L925/L957, L996, L1006, L1014, L1022. This introduces a new actual conditional witness-reduction lattice and a compatible genuine native negative checker. A fixed ordinary **computably enumerable** promise domain can restrict the standard witness-preservation obligation; invalid transformations on that domain still have a c.e. finite counterexample. In particular choose the promise that the protected anchor is actually satisfiable. Its positive ambient status and genuine hardness can then be preserved in all one-step witness additions without restoring full non-P U or assuming ANC/ANGC. The principal/relative-coatom and collision-cutoff proofs transfer to this conditional lattice, not the original unconditional one. No conditional coatom existence from P≠NP is claimed. This is a different way to remove the old ambient-preservation obstruction, rather than trying to prove every old ambient-negative key has a valid P separator.

## 1. Actual c.e. promise and witness reductions

Let x denote a fixed finite tuple of actual binary words with genuine framing and combined size m=|x|→∞ along a nonprincipal full U. Fix a standard actual old raw generator A=a(x) and an ordinary fixed c.e. language D of such framed x, with D∈U. Assume A internally negative in the FP hull (every fixed actual FP witness routine fails U-largely). The most relevant choice is

    D = { actual x : ∃a_0 V(A(x),a_0) },

which is NP and c.e.; for the original P≠NP hard-input construction L902, A(x)=x and this domain is already U-large. The actual standard promise may be more restrictive (e.g. decidable ordinary exact finite ambiguity conditions). We do not treat D as a P-checkable guard or require computing D inside the hull. Its role is an external restriction on an actual standard implication, for which finite counterexamples remain effectively enumerable.

Write F≤_D G if G⇝_D F: there is one fixed ordinary actual FP witness transform t(x,w) and actual old P guard S∈u such that for ALL actual finite x,w,

    x∈D ∧ S(x) ∧ V(G(x),w)  ⇒ V(F(x),t(x,w)).

Other represented auxiliary certificates can be incorporated in the fixed transform/guard exactly as L902. No requirement that the transform be correct outside D, and it is not given a D-membership certificate or actual anchor witness as input. Globally valid unconditional reductions give conditional reductions; converses not claimed. Validity on D is ordinary universally quantified standard truth, not a semantic shortcut for an actual finite check. Invalidity is c.e.: enumerate actual x in D, actual w, evaluate P guard, verifier and transform, and find a failing witness implication. Actual FP clocked programs always terminate; membership in D can be slow but its ordinary enumerator is fixed. If D is A's positive set, one can instead enumerate actual A witnesses as the finite evidence that x∈D.

All actual L996 lattice operations and laws work unchanged after restricting standard implications to D: native conjunction projects/combines real verifying words, native finite disjunction injects/projects a selected branch, distributivity checked by the actual selector transformations. Reflexivity/transitivity and equivalence of represented raw words (true equality P guard) remain. Top false, bottom true, even though D may not be P. Internal positives form prime ideal (and negatives prime filter) by the actual branch and conjunction rules. A is negative; if F⇝_D A then F negative because any actual represented F witness on the true old guard and D-large event would give A. Thus conditional degrees are legitimate for the internal model. They need not coincide with the old unconditional degree lattice.

For any fixed new auxiliary tuple z, the promise on extended actual parameters is D^↑={(x,z):x∈D}, a fixed c.e. language. Conditional witnesses/reductions already valid at prior stage remain valid ignoring new parameters; all actual true guard implications transfer under old P-type and D-large preservation. One may also fix a narrower c.e. promise D'⊆D that remains U-large when desired, but then the conditional degree lattice may gain new reductions and must be evaluated for D'. No arbitrary noncomputable full-U subset may silently be used as a c.e. promise.

## 2. A genuine compatible L902 negative certificate checker for conditional reductions

For fixed standard D and A=a(x), enumerate all pairs of genuinely clocked actual ordinary FP relations and transformations

    Q_r(x,F,c_0),     T_r(x,F,c_0,w).

Intended conditional admissibility:

    ∀ actual x,F,c_0,w:
      [ x∈D ∧ Q_r(x,F,c_0) ∧ V(F,w) ]
         ⇒ V(a(x), T_r(x,F,c_0,w)).

This is exactly L902's witness-preserving negative certificate implication, except for the fixed c.e. promise x∈D. Invalidity is c.e. by dovetailing actual enumeration of membership in D, actual finite candidates F,c_0,w and fixed clocked program evaluations (for A-positive D, membership is witnessed by actual a_0 with V(a(x),a_0)). If a violating quadruple exists, it is eventually found and its ordinal r permanently blacklisted. No oracle, theorem prover or D-membership decision is needed. Compute the blacklist after m actual elementary steps of this one FIXED learner, using genuine polynomial overhead as in L902. Every fixed invalid r is eventually blacklisted, every valid r never. The slow D enumeration is counted step by step, not completed as a hidden computation.

Use the same genuine L902 checker: supply actual selected ordinal enumeration record r and c_0; check genuine complete interpreter history of accepting Q_r; require r not in the bounded blacklist; explicitly supply and check complete actual interpreter histories of the first r old witness routines h_j(x), each with ¬V(F,h_j(x)). Everything checked in fixed FP in literal inputs and certificate size. For a FIXED conditionally admissible r accepting F on a represented c_0 and true old P guard, actual traces, fixed-r first solver checks and certificates have fixed polynomial size in x. Correctness on D implies F negative if it reduces to A; thus all these first-r solver checks indeed fail U-largely and genuine certificate is represented.

**Internal compatibility:** suppose a fixed represented F has both a represented genuine verifying word h_j(x) and represented accepted negative certificate on a U-large event. By first-r guard, accepted ordinal satisfies r<j on this event, so partition into finitely many possibilities and fix one r U-largely. That r cannot be invalid because bounded blacklist eventually flags every fixed invalid ordinal as m→∞. On the actual U-large intersection with D, admissibility of that fixed r supplies a genuine A witness from represented inputs x,F,c_0,h_j(x), by actual T_r. This is a fixed ordinary FP routine of x (dummy defaults off wellformed data) contradicting A hard. D membership itself is NEVER asserted to be a represented certificate or P test. Only the external U-large condition is used in the proof, just like A's ambient truth in L902. There is no fake trace: the checked computations, solver failures, native accepted certificate and output witness are genuine.

Consequently if EVERY internally negative represented raw F admits actual conditional reduction F⇝_D A, its conditional reduction certificate is represented and every internally positive raw F has represented actual positive witness. All LCC compatibility/coverage premises of L902 §2 hold with this actual fixed FP negative checker. Its genuine finite-parameter native ordinary execution/terminal-trace construction therefore supplies conventional TotalDec in this hull. Under the usual standard truth premise (e.g. P≠NP) this gives the corresponding conditional negative-bound nonproof via L902. The residual cofinality is in the **conditional** degree lattice, not necessarily the unconditional lattice. The checker is only internally compatible in the D-large hard-anchor hull, not a globally sound ambient UNSAT prover. This is legitimate for the same internal model criterion as L902.

The argument applies to arbitrary actual full U with D-large and A-hard, even if D membership has enormous witness size as a c.e. computation (the learner only simulates bounded actual prefix); no promised membership algorithm needed by the actual native machine. It does not permit a non-c.e. external truth oracle as D.

## 3. Exact one-witness extension preserving the promise and hardness (no ANC/ANGC)

Fix old M over x, D∈U and negative A. Want a genuine extension over (x,w) with represented actual F=f(x) witness w, old P-type preserved, A negative, and D^↑ in the new full U*. We DO NOT require U* project to old arbitrary subsets of U. The exact condition is

    Such an extension exists iff F↛_D A in the OLD conditional lattice.

Necessity: an actual conditional old reduction applies to represented F witness, old P guard true and new D-large event, contradicting A negative.

Sufficiency by actual finite-intersection construction. Consider genuine finite pairs (x,w) and impose:
* full genuine witness validation V(F(x),w);
* actual promised x∈D;
* inverse images of all old true P guards in u;
* for each actual fixed FP h_i(x,w), ¬V(A(x),h_i(x,w));
* unbounded |x| (exclude all finitely short raw inputs).

If a finite subfamily failed, after intersecting its finitely many old P guards and deleting finitely short inputs we would have an actual old P guard S in u such that for EVERY actual x∈D∩S and EVERY genuine F witness w, at least one of the finitely specified h_i(x,w) verifies A. Try that finite portfolio, testing original verifier, and output first success (dummy default if none). This is one actual fixed FP transformer of x,w, valid on D∩S. It gives F⇝_D A, contradiction. This argument also handles an empty promised fiber on S by actual vacuity. If finite intersection is only finite rather than empty, remove all finitely many relevant x (w has actual fixed polynomial dense length bound for fixed F, so finitely many pairs per x). Ordinary nonprincipal ultrafilter existence yields the specified actual extension. All new representations are actual FP in x,w; old P-type and D-large condition retained, A negative by actual solver failures. No arbitrary extension of full original U has been postulated.

Thus with D the actual SAT-positive anchor domain, genuine protectable witness extensions can retain A **ambient-positive** and internally negative without any ANC_A or ANGC assumption. This explicitly repairs the earlier preservation gap for the particular ambient fact needed by the conditional checker, not for arbitrary old negative NP events.

Finite protected family version is identical: for actual old negative keys A_1,…,A_k require each solver portfolio fail each protected key. Failed finite intersection yields an actual transformer into genuine native disjunction of the A_j by outputting the successful tested branch. Hence exact obstruction is F⇝_D meet(A_1,…,A_k). With A as distinguished member protected, D-large A ambient positivity persists. Query tuples are fixed literal finite CNFs and all maps fixed FP. This recovers L925/L1006 finite-profile protection with the correct conditional standard validity and without full-old-U projection.

Iterating bounded witness additions with D^↑ preserved gives the countably generated cofinal saturation of old L966/L1006 while retaining A ambient positivity; no ANC/ANGC. As before this union is NOT claimed one fixed finite-parameter hull with a native TotalDec machine. The new actual checker is usable once a finite conditional cofinal parameter is obtained.

## 4. Conditional maximal ideals and relative-coatom/collision route

All L1006 maximal-avoiding-ideal arguments depend only on the actual bounded distributive witness lattice, finite conjunction/disjunction maps, and finite protected-family extension criterion. Replace ≤ by ≤_D and every violated-extension inference by §3. Given a maximal ideal I avoiding A containing original old positives, its complementary prime filter P consists of genuine old negatives. For every F∉I there is actual C∈I with F∨C⇝_D A. Pack a finite collection of positive I requests and protect finite lists of P negatives: their actual meet (native disjunction) belongs to P, so no reduction from the positive conjunction in I to that meet. By the conditional finite extension criterion a genuine finite extension satisfies those positive witnesses and fails all chosen negative routines, with D retained. The same finite-slot actual packing and ultrafilter proof as L1006 therefore gives one finite parameter realizing the whole OLD truth profile selected by I, old P-type, and D-large hard A. Every surviving OLD negative conditionally reduces to A; new-query closure remains a separate obstacle. This is an actual one-step result, not automatically full cofinality.

In particular the relative-coatom sufficiency theorem of L1022 transfers to the conditional lattice. Suppose old b=B∧A is a coatom of conditional interval ↓_D A, where B is an actual bounded native query of canonical FP relation R(x,z). Set

    I_b^D = {F : F∧A ≤_D b}.

One adds genuine B witness protecting A and D by §3 (B↛_D A since b<A). Its actual b witness is represented; every I_b^D member gets genuine disjunctive fallback positive witness (old conditional b→D(F,A), applied on the D-large event; A branch cannot verify representedly). If old collision query E_R lies outside I_b^D, coatom gives A≤_D E_R∨b, so any represented distinct valid alternative z' contradicts A on D-large. Hence conditional relative uniqueness. For any new F=f(x,z), bounded old projection H_F is genuine; if H_F∈I_b^D it has actual represented witness via b fallback, whose projected z' equals z; if outside I_b^D then A≤_D H_F∨b and supplied new F witness with actual current z gives conditional reduction F⇝_D A. Thus genuine finite conditional cofinality and the checker of §2 yield actual TotalDec under that coatom/collision premise.

The same relative packing cutoff works: sorted actual B^[r]-lists, B^[r]∈I_b^D and B^[r+1]∉I_b^D (or actual variable FP polynomial adjacent cutoff). Add B^[r] in §3 preserving D and A. Actual collision (two distinct lists) gives r+1 distinct R cores and A via old b join. Those maps are true conditionally on D and actual P guards; equality of represented tuples follows. Since B∧A=b and B^[r]∈I_b^D, one represented B witness from first tuple member gives actual disjunction witness B^[r] or A, hence another represented r-list; relative uniqueness makes it current tuple. Therefore the resulting cofinal extension can be collapsed to its single first core, exactly L1022 but without ANC_A/full U.

If R has at most K distinct actual normalized witnesses on ALL x∈D on some old actual P guard, B^[K+1] is conditionally degree-top (no such actual promised witness). Finite relative cutoff exists as before. Literal global uniqueness is unnecessary. If original U merely has bounded count U-largely, one may choose the new fixed promise

    D' = D ∩ {x : actual R-core count≤K}.

The count condition is ordinary decidable by finite exhaustive enumeration of the polynomially bounded core words (not ordinary guaranteed polynomial time). D' is c.e. via enumeration of D and this decidable filter, U-large. Recompute the CONDITIONAL lattice for D'; finite ambiguity now holds on the whole promise. The old anchor still hard and any previously valid D-reduction stays valid on D', but the conditional coatom property need not survive narrowing. No automatic inference of an existing coatom/ideal across the new quotient. This is not using an ambient count computation as a native polynomial guard: blacklist learner handles its actual unbounded enumeration honestly.

## 5. Additional effective-promise scope and residual obstacle

This mechanism can encode any FIXED actual c.e. promise, including particular finite conjunctions of NP events or any fixed decidable finite constraints on actual SAT satisfiability/witness counts. Since each actual finite SAT instance can be exhaustively decided, any fixed NP/coNP condition is decidable outside FP and allowed here. It is not a mechanism for silently encoding a whole noncomputable old type U: the learner must enumerate the fixed actual promise, and every invalidity on that promise must eventually produce a genuine finite flagged counterexample. Nor can one replace the actual closed native verifier with a promise oracle. Whether one can choose an effective hard promise and a corresponding conditional coatom or cofinal finite model from P≠NP remains open.

There is no contradiction with earlier L966/L976 statements on ANC/ANGC. Those results sought **ordinary globally valid reductions** and preservation of FULL original U, including arbitrary old NP negative choices. The present result deliberately permits standard validity restricted to one fixed c.e. domain D, which is enough for model-conditional compatibility with a genuine hard anchor. Old NP statuses outside the promised facts may change across extensions; no preservation of NEG formulas as ambient facts unless specifically protected. Actual old P guards, hard A, D-large status, represented positives and genuine D-reductions remain. The native negative checker still uses only actual finite witness/trace checks and a bounded effective blacklist.

Thus two concrete gains: (1) under standard P≠NP choose the ordinary c.e. D=SAT(A), obtain conditional hard-anchor saturation preserving ambient positive A without ANC/ANGC, and (2) if an actual relative coatom with finite promised ambiguity or outside collision exists in that conditional lattice, the genuine finite-parameter TotalDec follows via a new compatible checker. This is a principled weakening of the earlier sufficient assumptions, not a proof of the remaining coatom/self-cofinality gap.
