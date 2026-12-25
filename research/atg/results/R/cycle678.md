# R678 — Active-and-frozen accepting Stream components preserve genuine parser induction and terminal persistence

Dependencies [R670](cycle670.md), [R606](cycle606.md), [R614](cycle614.md), [D616](../D/cycle616.md), [D94a](../D/cycle94.md), [NATIVE_EQUIVALENCE_618](../../NATIVE_EQUIVALENCE_618.md), [Cycle676 direction](../../CYCLE_676_HANDOFF.md). Distinct from R670's fabricated zero parser state and Z681's parser-repair approach: leave actual parser, table, arithmetic and all their induction untouched; modify **Stream606** on whole nonstandard active-and-frozen components, using a well-packed terminal snapshot with genuinely verifying output. Gives a model of the actual defining equations with no Wshort witness while satisfying several explicit genuine open PIND conclusions that involve Stream itself, including global frozen-tail equality, same-length equality, time/resource bounds and terminal persistence. A different explicit PIND instance fails. Not a bare PV model or original W_run-equivalence model.

## 1. Genuine trie compactness, with unlisted inputs staying live

Start in the standard numeric structure S interpreting all original 119 stream606 symbols genuinely. Add c and a new pair parameter p*. Require

- c>every standard numeral, ValidShort606(c)=1;
- Wshort606(c,numeral p)=0 for every standard p;
- Good606(c,p*)=1, |p*|>each standard numeral, and Wshort606(c,p*)=1;
- for every p,y, if Good606(c,p)=1 and the decoded Stream606(c,p,y) state is terminal (≥q(c)), the row satisfies actual Success606(c,p,Stream606(c,p,y))=1.

The last is a universally quantified assertion about actual finite c, all true Good marked pairs, and actual elapsed-recursion arguments. It is consistent with failures because failures can stay live forever. It is not assumed for arbitrary c.

Every finite constraint set is genuinely realizable in standard structure. Make an actual finite trie as in R670/D94a, solving each of the finitely many listed standard positive raw inputs with one actual verifying answer; duplicates use any one answer. Initial left step1 and n data steps2..n+1, right sentinel step n+2 dispatch to hardwired answer, followed by at most n actual append steps (last enters accepting terminal); empty accepts at sentinel. Thus ≤2n+2≤Q. All work untouched. **Outside the trie or at an unlisted sentinel, enter a permanent live nonemitting self-loop, not reject.** Hence any terminal on any positive raw word is a genuine verifying accept, and persists. Explicitly fill all36 rows per state, no hidden input or witness access. Add arbitrary unreachable legal states, shift terminal labels and re-encode header/row destination widths preserving live transitions and runtime; can make c exceed any finite bound. Pick p* containing a positive raw repetition of the native unit x_1 with actual verifying assignment 1, sufficiently long not to be in the finite trie and exceeding required |p*| bounds. Its genuine run is live forever, hence actual full trace is a Q-failure. This realizes all finite restrictions including the universal terminal-success condition. Thus compactness produces an elementary nonstandard model M of Th(S) with c,p*. Retain all numeric and formed interpretations initially. In particular p* and c are nonstandard.

For any (c,p) with Good=1 and original Wshort=1 in M, **all original stream rows are live**: if any were terminal, imposed condition gives verifying actual Success at that row. Standard true frozen-halt persistence and global clock-freeze in M imply same snapshot at actual Final (SC length ≥T on Good), hence Success there, contradiction. This reasoning uses only unchanged old interpretation in elementary model; it does not appeal to the future modified Stream or assumed missing native trace totality.

## 2. Exact terminal snapshot and external active component modification

For each nonstandard p such that Good606(c,p)=1 and Wshort_orig(c,p)=1, let n=N606(p), m=AssignLen606(c,p), a=Assignment606(c,p), q=Q606(c), A=|c+p+255|, b=2A+4, C=(|p|+2)^2, T=(n+2)^2. True Good grammar implies |p|=2n+2+m, 0≤m≤n. Since p nonstandard, n nonstandard. Actual old packing layout from R606/D616: five b-bit scalars, work arrays each C+1 cells width2, output starts OO(c,p,0)=5b+4(C+1). Define in the unchanged arithmetic the packed value

    s* = q + (n+1)·2^b + m·2^(4b) + a·2^(5b+4(C+1)).

This encodes state q (accept), input right sentinel n+1, zero true work heads and both work arrays blank, output length m and exact supplied checking assignment in native append order, later output bits zero. Scalar fit and packing bound follow unchanged D616 true identities in M, including L=5b+5C+4≤|WC| and L<(A²+1)^2=bound exponent. Thus s* strictly below Bound606(c,p), and original unchanged verifier gives

    Success606(c,p,s*)=1.

This is a **nonstandard stream interpretation**, not an actual reconstruction of c's native successful trace or a claim machine reads separate checking assignment. Output is used only as data to define one allowable packed terminal fixed point of its local transition function in the weakened source theory.

Replace only Stream606 initially, on same domain, by

    Stream*(e,p,y)=s*(c,p)
       if e=c, p nonstandard, Good_orig(c,p)=1, Wshort_orig(c,p)=1,
          and |y|>2n(p)+2+k for EVERY standard k;
    otherwise Stream_orig(e,p,y).

The external cut is invariant along every legitimate binary notation parent-child edge (length differs by one; even zero edge excluded), and no base modified. It is upward closed by length, wholly inside |y|>2n+2. Since n nonstandard, T−(2n+2) is nonstandard positive, and the whole region |y|≥T lies in modification. In fact it also contains active pre-clock components; e.g. choose a word whose length is 3n+3, between cut and T for nonstandard n (such length representatives exist in unchanged M).

On each affected edge both parent and child recursive values are s*. Actual StepGuard has state<q factor false at s*, so Step606 selects s* and its Cap leaves it unchanged. Therefore actual Stream606 common h0/h1

    Cap606(If606(Lt606(|y|,Time606(p)), Step606(e,p,z), z), Bound606(e,p))

returns precisely s* regardless of active-vs-frozen branch. Bound holds. On unaffected edges all old values/terms unchanged and defining equations remain true; no crossing edge because cut invariant under finite length differences. Base at zero unchanged. This is why moving to terminal state permits modifications *inside* active recursion, unlike merely zeroing a nonemitting frozen tail.

Actual literal dependency audit [streammodel678.py](../../experiments/ground_stage/streammodel678.py) finds exactly two later transitive descendants of Stream606, both term-only: Final606 and Wshort606. Recompute these two from their existing definitions. All other 119 formed symbols and all earlier recursions remain old; in particular CnfRec/CnfFinal/Good/Verify, actual Step and Success, arithmetic/packing, validity, native table decoding untouched. Exact common Step/freeze h AST and actual Final clock checked. Finite control serializes genuine trie+loop tables with four unreachable paddings, checks actual accepting times on listed inputs and true live failures outside list, and the packed accepting fixed-point shape/output verification in 20 standard tests. This checks actual source semantics and dependency syntax, not the nonstandard model theorem.

## 3. Direct no-witness condition

For each modified pair, |SC|=A²+1≥T and hence Final*(c,p)=s*. Good=1 unchanged, Success(s*)=1, so Wshort*(c,p)=0. For any unmodified pair at c, Wshort was already false: standard p handled by original trie compactness, non-Good false, and nonstandard Good original-success false. ValidShort unchanged. Thus

    ValidShort606(c)=1 and ∀p Wshort606(c,p)=0.

As in R670 this is the actual syntactically formed numeric bad type, *without* asserting original Run/Trace equivalence derived using stronger induction. No standard refuter or P≠NP premise needed.

## 4. Explicit genuine induction constraints preserved

The base model M was an elementary extension of the standard structure. Therefore every sentence in the unaffected-symbol reduct (all but Stream606, Final606, Wshort606) keeps its truth, including all parser and native verifier open induction, actual parser invariant theorems, and R670's exact failed n=0 parser PIND (now restored). More strongly the modified structure satisfies the following universal assertions involving actual Stream, so any PIND instance with the listed universally true conclusion is valid. Each assertion uses genuine old symbols and actual good/time guards, and the displayed open formula variants are actual instances of original notation-induction schema.

**Length symmetry.** For all e,p,u,v with |u|=|v|, Stream*(e,p,u)=Stream*(e,p,v). In M universally true (common even/odd recursion); modified set depends only on |y| and s* independent of y. For explicit open PIND with parameter v use
    |u|≤|v| → Stream(e,p,u)=Stream(e,p,msp(v,SubRec606(|v|,|u|,v))).
Here actual SubRec606(x,k,clock) subtracts min(k,|clock|) with saturation; on guard subtraction exact, prefix has length |u|. Conclusion true. This also avoids requiring an arbitrary unattached exponent.

**Global clock freeze and anchor.** For all e,p,u,v with |u|,|v|≥T(p), Stream*(e,p,u)=Stream*(e,p,v). On unmodified pairs true old universal property; on modified pairs both in cut, same s*. Thus actual open anchor formula
    |u|≥T → Stream(e,p,u)=Stream(e,p,msp(u,SubRec606(|u|,T,u)))
holds everywhere. The prefix length equals T under guard. This is a genuine simple freeze induction conclusion (old recurrence selects previous state after T, value bound preserves Cap). No need to assert true earlier active values. Status stronger than changing only a late frozen tail, which might violate equality to exact T anchor.

**Resource and packed shape.** For Good pairs, set i=Cap606(|u|,T), s=Stream(e,p,u); actual decoded scalars obey
    state≤q+1, input≤min(i,n+1), headA,headB,outputlen≤i,
    outputlen≤C, |s|≤L.
These are genuine standard universal invariants (D616 row-projection bounds). On unaffected rows true in M; on fake row i≥2n+2, input n+1≤i, m≤n≤i, heads 0, legal state q, layout bound proven above. For fixed scalar assertions guarded by Good, quantifier-free formulas in u with e,p parameters, their PIND instances hold because conclusion globally true. Likewise pointwise work cell trit legality, no touched work beyond i, zero output beyond declared length, using individual bounded-index guards/parameters, are preserved: fake arrays blank and actual output field a fits m. These are not claims every D616 chronology theorem holds; shape and time bounds alone do not force authentic path.

**Terminal persistence.** For all e,p,u,v with |u|≤|v| and actual terminal state at u, the entire later snapshot equals the one at u (Good guard can be included). In unmodified pairs true old theorem. On modified pairs all original rows before cut are live by §1, so any terminal lies in modified cut, which is upward closed by length; later row is same s*. Hence genuine open PIND persistence formula with parameters e,p,u,
    (|u|≤|v| ∧ state(Stream(e,p,u))≥q) → Stream(e,p,v)=Stream(e,p,u)
holds everywhere. This also preserves imposed terminal-success property (all fake terminal rows verify). A modification that blindly inserts acceptance after an original reject would fail this invariant; restricting to original genuine failures of trie+loop source is the needed exact fix.

These universal assertions can be verified in standard model and their underlying selected PIND instances have globally true conclusions even after modification. Thus model satisfies significantly more than mere guarded definitions, including genuinely selected Stream inductions. No arbitrary finite set of induction axioms claimed, and not all universally provable PV matrices.

## 5. Explicit different PIND failure

Use compactness parameter e=c,p=p*. It is Good nonstandard and originally fails, hence all old stream rows live. Consider actual quantifier-free PIND formula with free parameters e,p and notation argument y:

    φ(y) := [CnfField606_0(e,p,Stream606(e,p,y)) ≠ Q606(e)].

(The snapshot state field is actual alias CnfField606_0, not new bit.) At parameters c,p*, φ(0) true: genuine valid initial state0, q≥1. For all y, implication φ(msp(y,1))→φ(y) true: within old components state always live, within modified components always accept, so both φ false; no legitimate edge crosses cut. For y=0 implication tautological. But at y=SmallClock606(c,p*) cut includes final clock and fake state=q, so φ false. Therefore the actual universally closed open PIND axiom instance for φ fails. This is not claiming the unconditional ¬accept conclusion was a bare PV theorem; it is the exact conditional induction axiom whose antecedent is true at these parameters of the constructed model. At least one genuine proof-closure consequence explicitly rejects this repair.

The full D616 projected chronology is not preserved if one compares to original genuine trace values: fake acceptance where original run remains live. We do not assert an original Run term can be freely changed while keeping all its induction. Our concrete PIND failure already demonstrates non-PV status.

## 6. Scope and next proof-sensitive boundary

Apply R670's elementary-extension/compactness lemma for adding every remaining literal prior-only function formation, preserving old language elementarily. Then all selected genuine universal constraints above, no-witness property and the explicitly false PIND persist. This extends the repaired model to full defining-only language with the specified actual induction fragments (not all induction for new symbols). Every finite bad-type stage using only literal definitions, base truths, unaffected-library truths, and the selected universal Stream invariants above is satisfiable by this genuine model. This is a larger well-defined stage family than R670, not evidence of full PI203 stage SAT. It shows that just adding parser induction, freeze-to-anchor, time/shape bounds and terminal persistence still leaves an active-component escape with a genuinely verifying terminal state. The authenticated induction proof has to track at least a stronger transition-sensitive invariant, not merely aggregate time/shape or final certificate validity. The displayed alternate PIND failure, and the distinct parser-active repair considered by Z681, are precise local boundaries, not progress claimed as bare fixed-quadratic independence.

No formulation change, new exotic clock, or arbitrary opaque predicate. The only nonstandard values are allowed by literal recursion equations on components not connected by a finite parent-child path to zero. Full bare PV rules out the constructed interpretation by exactly the cited PIND instance, so the original endpoint remains open.
