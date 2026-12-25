# D616 · Exact formed Stream606 step guards and internal Wshort606 equivalence

Cycle 616, D. Read [D608](cycle608.md), [Z32a](../Z/cycle32.md), [L22](../L/cycle22.md), actual [R606 formation script](../../experiments/ground_stage/make_stream606.py), actual [formed library](../../experiments/ground_stage/stream606_library.json) and its [alias map](../../experiments/ground_stage/stream606_aliases.json). Integrates L612 arithmetic, E613 packing and R614 parser proofs of the **actual named** 606 helper equations. Original marked native e, all 36 rows, true origins/sentinels, arbitrary own-output verifying assignment, inclusive Q(n)=(n+2)^2 unchanged. This is an S¹₂(PV) paper derivation and universal conservation argument, not a claim of a machine-checked Lean/PV derivation. Formation checker has authenticated the finite Cobham declaration syntax; the following proves its intended streaming semantics under the cited/helper proofs.

## 1. Exact helpers used

L612 proves the actual ZeroRec606/Not606/If606, LErec606/LE606, Eq606/Lt606, Cap606, PredRec606/Pred606 and SubRec606 equations with guards, using the actual formed definitions and binary arithmetic and notation induction. In particular comparison/equality flags are 0 or 1, If selects its branch under a Boolean flag, Cap(x,k)=min(x,k)≤k, Pred is saturated predecessor, and SubRec is truncated subtraction if its supplied notation clock covers the requested number of subtractions. Bit598 range and decomposition have the earlier genuine RUP/formation proof. These identities justify every relevant guard conditional in the code; no claim that both arithmetic If arguments implement meaningful native operations is needed on an unselected branch.

E613 proves actual PowRec606, LowRec606, Slice606, Replace606, BERec606 identities using the explicit cap Bound606 and WorkClock606. For K=|Bound606|−1, represented power P_j=msp(Bound606,SubRec606(K,j,WC)) for j≤K and j≤|WC| equals the singleton bit at j. PowRec returns P_j in this range. LowRec returns the low k bits with ordinary binary decomposition; Slice returns exact bits at explicit offset o and width k. Replace with o+k≤L≤K, |WC|≥o+k, |x|≤L preserves all bits outside the field, replaces inside by the low k bits of a, keeps length≤L, and no cap clipping. If a fits k bits its entire value is stored. BERec decodes exact big-endian row/token field with output length≤k. These theorems are for actual helper recurrences, not a different ideal bit packer.

R614 proves actual Valid606(e,p) iff original marked Valid(e), for all e,p; actual Good606(e,p) iff original Good(p), for all e,p; and Verify606 on raw formula view of length n≤A and emitted/assignment view of exact length al≤Capacity, using the same formed token recurrence, exactly matches native CNF grammar and true dense-answer verifier. The proof checks every token transition, invalid-token sticky ok=0, max unary index/complete clause truth/exact consumed width, every actual legal table row, marker extraction, dummy q convention, and physical output bits independent of supplied checking answer. Thus ValidShort606(e)=Valid606(e,2) is also original Valid(e), and Good606 independent of e. We use the full output case al≤Capacity, not merely supplied pair answer length. These parser and packing agreements are S¹₂(PV) universal theorems by their actual scan invariants and conservation. If any of these named helper theorems is withdrawn, the associated step below is a conditional proof obligation, not free standard extensional equality. Actual helper definitions are the R606 library (SnapshotField606_0..4 are aliases of CnfField606_0..4).

## 2. Correct exact clocks, field capacities and recursion-guard arithmetic

The actual definitions in make_stream606.py are

    a = ASeed606(e,p)=e+p+255,
    A=Width606(e,p)=|a| ≥ 8,
    SC=SmallClock606(e,p)=smash(a,a),       |SC|=A²+1,
    WC=WorkClock606(e,p)=smash(SC,65535),   |WC|=16(A²+1)+1,
    B=Bound606(e,p)=smash(SC,SC),          |B|=(A²+1)²+1.

Bound exponent K=(A²+1)². In particular **Final606 uses SC**, not B as notation clock. B is the value cap; WC supplies bit packing folds. This corrects D608's earlier provisional clock.

For Good606(e,p), PairShape holds with raw pair length≥2n+1 where n=N606(p). Thus |p|≥2n+2≥n+2, so n+2≤A and

    T=Time606(p)=(n+2)² ≤ A² < |SC|.

Capacity606(p)=C=(|p|+2)²≥T. FieldWidth606 b=2A+4. Actual packed snapshot has five b-bit scalar fields (state,input,A head,B head,output count), two 2-bit trit arrays of C+1 cells each, and C one-bit output slots. Its exact layout length is

    L=5b+5C+4
      ≤5(2A+4)+5(A+2)²+4
      =5A²+30A+44 ≤10A² ≤16(A²+1)+1=|WC|.

The penultimate inequality follows from A≥8: 30A≤4A² and 44≤A². Also 10A²<(A²+1)²=K for A≥8, hence every packed value of this layout is <P_L≤B. This is the required sharper WC bound, not merely a loose bound on B. For the actual coded offsets AO(j)=5b+2j, BO(j)=5b+2(C+1)+2j, OO(j)=5b+4(C+1)+j, every reached 2-bit trit field through j=C and one-bit output field j<C lies entirely within L. Scalar fields (offset kb, width b for k=0..4) do as well.

All scalar values fit width b on a genuine row. Effective q≤max(1,|e|)≤A, state≤q+1, input≤n+1, heads/output≤T; these are ≤C or ≤A+1 and fit in b. For example |C+1|≤2||p|+2|+1≤2|A+2|+1≤2A+3<b: elementary length law |x|≤x−1 for x≥3 follows by notation induction (parent smaller; base3) and length product/successor bounds. A+1 also fits. Legal trits 0/1/2 fit width2; legal output bit fits1. All bounds refer to actual e,p widths, not a larger source clock.

Formation in the actual Jeřábek rec schema provides each nonzero-child recursion equation under the bound guard h≤bound. For Stream606 both H0/H1 are Cap606(If606(Lt606(|parent|,Time606(p)),Step606(...),z),B); by L612 Cap≤B unconditionally, so the recursion equation itself is valid on every parent. On reached packed rows we prove its cap inactive. Similar packing subrec guards are already E613. We distinguish the proof that a guarded equation applies from proving the selected intended computation is unclipped.

## 3. Actual StepGuard606 on live rows; unselected terms do not need native semantics

Fix a checked original full Trace(e,p,z) with genuine Good(p) and its old row i≤T. The original trace fields include unique old state, input/head positions, two work arrays through T, output count/prefix, actual static width certificate, and exact old row transitions. Define canonical packing of row i into R606 layout: decode numeric fields, copy every old trit through T, place blank zero at all extra cells T+1..C, copy exactly the output prefix and zero all remaining output slots. This is a mathematically specified projection, not a new W helper replacing actual Step. One can state the comparison as a sharply bounded formula of actual SnapshotField/CnfField, Slice, AO/BO/OO and Bit598 assertions against the original trace row, plus length≤L. Thus no unformed projection function is needed for the final theorem; equivalently use an ordinary conservative PV packer routine. Field equality in these disjoint canonical slots, including high zero bits, entails numeric packed equality by binary extensionality.

On a valid live old row i<T, let s be that packed value. Original row invariant heads/output count≤i (moves unit, one append max), input range 0..n+1, state<q; numeric fields and trits agree. InputSymbol606 selects 0 at position0, 3 at n+1, otherwise S(Bit598(Formula606(e,p),Pred606(input))). Here Formula606 is the exact extracted raw F and interior input position x≥1 corresponds to its raw bit x−1. This is the actual original symbol 1 or 2. ReadA606/ReadB606 use exact Slice at **old** work heads; E613 guards hold by §2. Thus RowIndex606 computes exactly

    r=((4·state + inputSymbol)·3 + tritA)·3 + tritB.

It satisfies 0≤r<36q. RowOffset606 = q+1+r·(w+12) with w=|q+1|, and Dest606/Action606 use exact BE fields of this row. Z32a's static width certificate has numeric rows 0,...,q+1 and width forced to |q+1|, so these are exactly the fields checked by original Trace. Under Valid606, all row bits in these addresses exist, destination≤q+1 and every two-bit action 0/1/2. Every guard factor of actual StepGuard606 therefore true:

    Valid606;
    state < q;
    input ≤ n+1;
    headA,headB,output count ≤ C;
    both actual read trits ≤2;
    RowOK606(e,p,r);
    append code=0 OR output count<C.

The last follows from i<T≤C and count≤i, independently of whether append occurs. All guards are Boolean, so their product is exactly1. No external time cutoff or head-range promise beyond the genuine old row invariant.

If invalid table or old state already terminal q/q+1, StepGuard false by Valid606 or state<q. Other term arguments in its product, or Update606 evaluated as an unselected If argument, may have no intended live-row meaning, including a row offset beyond the table. This causes no proof gap: all symbols are total formed PV functions, comparison flags Boolean, the conjunction has factor0, and If606 selects the old packed s exactly. Cap(B) is inactive on this reached packed s by §2. This is the actual invalid/halted freeze. No claim that unselected RowOK/Replace calls meet live slice guards is required.

## 4. Actual Update606 reproduces every genuine old row

On a valid live row, selected SAct606_0,...,SAct606_5 and Dest606 are computed from the **original s**. This is the actual dataflow of make_stream606.py. The following replacement calls all meet E613's bounds using §2 and heads/count≤i<T.

1. SWriteA606 replaces the two-bit field at AO(e,p,old A head) with actual action0 trit. SWriteB606 replaces the two-bit field at BO(e,p,old B head) in that intermediate snapshot with actual action1 trit. Both trits fit2, fields disjoint; all other cells and scalar/output fields persist. The old source writes at current heads before moving, including final/terminal row. Extra cells >T cannot be written because old heads≤i<T.
2. SAppend606 selects the SWriteB result if actual action5=0. Otherwise Replace606 at OO(e,p,old count) of width1 writes Pred606(action5), exactly bit0 for legal code1 and bit1 for legal code2. The old count<C guard verified above gives available slot. Previous prefix unchanged; unused later output bits remain zero. This is append-only; no output field enters RowIndex or any SAct. The selected Replace is exact; an unused branch when code0 need not satisfy its intended bit semantics.
3. Update606's five scalar replacement values are all computed from **original s**, independent of preceding SWrite/SAppend intermediate data:
   - actual Dest606;
   - Min606(Move606(old input,action2),n+1), with Move saturated Pred on code0, same on1, S on2. This is true left and right sentinel clipping;
   - Move606(old A,action3), Move606(old B,action4), saturated at true origin0, no artificial upper clipping;
   - old output count if append0, otherwise its successor.
   Their sequential wr replacements are disjoint scalar slots, preserve every tape/output change from 1–2, and all values fit b. Moved work heads≤i+1≤T≤C, updated output count≤i+1≤T, destination≤q+1; input≤n+1. The old terminal destination is written together with all other actions, not used to suppress the terminal append.
4. Every intermediate Replace result has layout length≤L; E613 cap cannot truncate. Update and Step's outer Cap therefore leave the actual packed result unchanged. The original checked Trace row i+1 has exactly these writes/moves/state/output, and all untouched cells persistent, so the result is precisely its canonical packing, including padded zeros beyond T and beyond output count.

For an already terminal or invalid row, §3 gives literal freeze of all fields, also matching Trace. This establishes the pointwise actual Step606 row-projection equation under Good and the original checked row invariant, with no appeal solely to standard machine equality.

## 5. Explicit S¹₂(PV) notation induction on actual Stream606

Fix arbitrary e,p,z in S¹₂(PV) with original Good(p) and checked complete old Trace(e,p,z). Let i(u)=min(|u|,T). Define the bounded RowAgreement assertion for s=Stream606(e,p,u): actual decoded fields match original trace row i(u), including canonical padding through C and zero high bits. The universal field checks quantify only over positions bounded by C or L≤|WC|, so are sharply bounded (or ordinary equivalent fixed Boolean folds). Thus notation induction in S¹₂(PV) applies with parameters e,p,z.

Base u=0: Init606(e,p)=If606(Valid606(e,p),0,S(Q606(e))). In valid case all packed fields zero = state0, all heads0, both arrays blank and no output. Invalid case only rejecting-state field q+1 nonzero; same effective q (q1 dummy if missing/zero header, positive malformed header actual q). Original Trace row0 requires exactly this. Packing fits B. ValidShort606 agrees original Valid by §1.

Step u≠0, parent v=floor(u/2). Actual Stream606 guarded recurrence H equation valid by Cap≤B in §2; |u|=|v|+1. If |v|≥T, Lt606(|v|,Time606(p)) false, H selects prior z=s and Cap preserves it; i remains T. If |v|<T, H selects actual Step606 on the induction packed row i=|v|, and §§3–4 prove next exact old row packing, including native halted freeze; Cap remains inactive. i(u)=i+1. Thus the bounded induction closes for all u. In particular actual Final606(e,p)=Stream606(e,p,SC(e,p)) uses i(SC)=T by §2. The original last update from T−1 to T has been executed; a live state at T is nonsuccess, a terminal accept at equality with its own append is accepted exactly as original.

This proves, in S¹₂(PV) using the actual formed stream symbols, the universal row comparison

    Good(p) ∧ Trace(e,p,z)
      → RowAgreement(Stream606(e,p,u), original row min(|u|,T)).

All parameters can be nonstandard. No external standard enumeration or table correctness oracle assumed. Since RowAgreement is a sharply bounded formula of fixed PV terms (or its equivalent open Boolean fold), universally close and apply the same Buss universal/∀Σᵇ₁ conservation theorem used in Z32a. The appropriate theorem is about fixed conservative PV definitions; it does not permit replacing an independently named predicate by a standard equal algorithm without this proof.

## 6. Exact Wshort606↔original W_run and scope

Original Z32a proves the particular full trace of Run(e,p) universally. Instantiate the row theorem at z=Run(e,p), u=SC. On Good(p), Final606 has exactly true original final state/heads/output count/ordered prefix. Actual Success606 = Valid606(e,p) and Eq606(state,Q606(e)) and Verify606(e,p,Formula606(e,p),N606(p),Out606(e,p,s),SnapshotField606_4(e,p,s)). Its first two tests equal original valid/accept tests. Out606 uses Slice at OO(e,p,0) of width actual final ℓ≤T≤C and is exact ordered raw output of old trace. R614's Verify lemma applies with al=ℓ, not necessarily supplied positive checking answer length. Thus native output verifies exactly when original trace's own emitted output verifies; no comparison with the checking input assignment. This yields on Good(p) the actual original Succ equivalence. For invalid e the rejecting initialization/freeze and Valid factor0 agree with original nonsuccess. For malformed or unsatisfied checking p, both Good functions are false; Wshort and W_run both false, even if irrelevant fallback extraction outside Good differs (D608's precision). Unconditional original W equivalence does not need all malformed rows byte-identical.

All Good606, Valid606, Eq606 and Verify606 factors are Boolean by the helper invariants, Not606 is Boolean, and Boolean products stay in {0,1}; thus Success606 and Wshort606 take only 0 or 1. Using exact Good606↔Good from §1 and original definition W_run=Good∧¬Succ(e,p,Run(e,p)), we obtain the universal theorem

    ∀e,p [ Wshort606(e,p)=1 ↔ W_run(e,p) ].               (D616)

This is derived in S¹₂(PV) and universally conserved to bare PV₁ with the fixed conservative definitions, as in Z32a. Therefore the actual formed Wshort606 no-witness term condition Wshort606(c,t(c))=0 (using its Boolean range from the helpers) is proof-equivalent to original W_run(c,t(c)) false for every actual fixed term t. ValidShort606 likewise is original Valid(e). The same finite bare provability question for L₂ is preserved by conservative definition elimination, rather than by a standard extensional equality shortcut. The root can promote the selected ground instances of this theorem as reviewed paper derivations once Z617 independently accepts the actual helper proofs.

Authentication boundary: formation of actual 606 definitions and earlier literal/RUP BIT helpers is machine-checked; D616's exact guard arithmetic, parser correspondence and notation induction/conservation constitute a mathematical proof, not a serialized PV proof object or Lean formalization. If any referred L612/E613/R614 helper correctness theorem is not accepted for its **actual** formed functions, the corresponding proof remains conditional. No additional unsupported Step helper premise found beyond these explicitly used named lemmas and prior Z32a original Trace/Run theorem. The actual 606 library uses the corrected SmallClock/WorkClock/Bound arithmetic and selected guards, not D608's provisional clock. No new auxiliary source example. Authentication helps make the genuine direct-term bad-type target precise; P≠NP⇒all genuine stages SAT remains the separate open endpoint theorem.
