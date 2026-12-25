# R686 — Finite authenticated mirror-PIND families force unbounded recursive support of model repair; matching repair

Dependencies [R670](cycle670.md), [R678](cycle678.md), [L596](../L/cycle596.md), [L604](../L/cycle604.md), [L612](../L/cycle612.md), [R606](cycle606.md), [R614](cycle614.md), [D616](../D/cycle616.md), [Cycle684 direction](../../CYCLE_684_HANDOFF.md). We now allow a finite collection of genuine open PIND schema instances chosen to defeat any fixed bound on the number of changed recursion interpretations, rather than a predefined list of native shape invariants. There is a concrete sharp support-spread theorem and explicit matching repair for this family. It does not meet arbitrary finite PIND sets or prove bare PV₁ nonproof. No P≠NP/true-refuter assumption for these model statements.

## 1. Model comparison framework

Use the actual 119-symbol stream606 library with its original marker, native table/verifier and fixed inclusive quadratic Wshort. Its prior-only formation includes 12 genuine recursions, listed below. Extend the standard structure by the actual finite mirror library of §2, interpreted by their genuine formed functions. Take an elementary nonstandard model M with valid c, c>every standard numeral, Wshort(c,p)=0 for every standard p, and a distinguished nonstandard p* with Good(c,p*)=1 and original Wshort(c,p*)=1. As in R678, finite satisfiability by actual native finite tries solving all specified finitely many positives and remaining in a permanent live self-loop on every unlisted raw input (including a sufficiently long repeated-unit p*), with arbitrary unreachable padding. Also impose on c that every terminal row of every Good input is a genuine verifying success; then original Good failures stay live as in R678. These ordinary first-order constraints are satisfied by each such standard trie. No model of bare PV with c perfect is assumed.

By a repair here mean reinterpretation on the same numeric domain M, with base arithmetic unchanged, satisfying all literal definitions in the chosen library and actual no-witness type ValidShort(c)=1 ∧ ∀p Wshort(c,p)=0. Count how many **recursive function interpretations** differ anywhere from their original interpretations in M. Term composition symbols are forced by their literal equations and are not independently charged. This is a mathematical model-comparison support count, not time, number of modified field values, proof length or proof-degree bound. We permit arbitrary changes to any selected recursion, including helper functions, at any input. No restriction to R670/R678's externally defined cuts is imposed in lower-bound argument. We do not presume every potential model of bare PV is a repair of an elementary standard model of this form.

## 2. Actual prior-only mirror symbols and PIND instances

For each original recursion f=D-rec(a,y), where a denotes its parameter tuple and actual defining constituents g,h0,h1,b, and each j=1..K, introduce a genuinely separately formed recursion f_j(a,D,y), with an additional dummy parameter D. Its constituent term functions have the corresponding expanded arities. For example,

    g_j(a,D) = g(a) + ((D · tag_g) · 0),
    h0_j(a,D,y,z) = h0(a,y,z) + ((D · tag_0) · 0),
    h1_j(a,D,y,z) = h1(a,y,z) + ((D · tag_1) · 0),
    b_j(a,D,y) = b(a,y) + ((D · tag_b) · 0).

Each tag is a distinct structurally encoded ordinary finite numeral, and each wrapper uses only actual earlier constituents, multiplication/addition, and zero. They are genuine prior-only Def2.2 term formations, not new oracle predicates, not duplicate alias names for an identical structural code. With unchanged base arithmetic and literal wrapper equations, all wrapper values equal exactly the original constituent values, even if the latter have been reinterpreted. Form f_j by actual guarded notation recursion on final y, same constituents up to wrappers, with declared bound b_j. Both base and every legal step are the real guarded Def2.2 matrices.

The genuine open PIND matrix for each f,j is

    φ_fj(y;a) := [ f(a,y) = f_j(a,0,y) ].

Use exact universal closure over a of the PIND axiom

    ( φ_fj(0;a) ∧ ∀y( φ_fj(msp(y,1);a) → φ_fj(y;a) ) )
         → ∀y φ_fj(y;a).

This is a type-valid actual open PIND schema instance. It is NOT an unconditional equality root sneaked into a defining-only stage. Its antecedent will be proved true in the relevant earliest-change argument. In the genuine standard interpretations of all these functions the equality holds, as §3 checks guards and ordinary induction. Thus it holds in M before repairs.

Generator [mirror686.py](../../experiments/ground_stage/mirror686.py) constructs K=3 for all 12 recursions, actual prior-only library, 36 separately formed mirror functions, 288 literal new formation schemas, plus 36 precisely parameterized open equality matrices and base/parent substitutions. L604 formation checker verifies structural codes distinct and actual signature/arities; term checker verifies all matrix substitutions. Files mirror686_library.json, mirror686_schemas.json and mirror686_pind_instances.json are exact syntax/control artifacts (not a machine proof of semantic model theorem). Arbitrary fixed K by the same finite construction.

## 3. Actual original guard truth in M

The lower bound does **not** assume unconditional recursion equations for all possible altered z. It needs guards only at genuine original recursion values (from an unchanged mirror, or base). All 12 source functions have that exact standard guard truth at every parameter, including nonsensical raw machine inputs, for the following reasons.

| original recursion | genuine base/step value bound |
|---|---|
| LSBRec604 | base0, even0, odd1, bound1 |
| ZeroRec606 | base1, both steps0, bound1 |
| LErec606 | base1, Boolean step on Boolean z≤1 (actual bit extraction, nested Boolean If), bound1 |
| PredRec606 | genuine predecessor: base0≤0. For nonzero parent y, z=y−1, even h=S(2z)=2y−1≤2y; odd h=2y≤2y+1 also at y=0. Bound child argument |
| SubRec606 | base x, genuine z≤x, saturated predecessor or retention remains≤x |
| PowRec606 | base and selected step capped by cap |
| LowRec606 | base0 and selected step capped by cap |
| BERec606 | base0 and selected step capped by cap |
| PrefixRec606 | base0, bound |x|; retain z≤|x| or increment only when z=|y| and S(|y|)<|x|, so within bound |
| ValidRec606 | base1, Boolean product of z≤1 and actual Boolean RowOK or retain, bound1 |
| CnfRec606 | base packed value capped by BB(e,p); active CnfStep packed value capped by same BB (even arbitrary state fields); inactive z already≤BB; all selector flags genuine Boolean |
| Stream606 | base 0 or q+1≤BB by genuine header/packing bounds; both h branches explicitly Cap≤BB |

These bounds follow actual L612/R614/D616 helpers or direct standard arithmetic as indicated. Even zero edge absent, odd child1 allowed with parent0. In standard structure these are universally true comparisons involving genuine genuine f(a,y), hence survive in elementary M. The standard mirror wrapper equality follows by unchanged zero-term arithmetic; ordinary induction on y notation gives mirror_j(a,D,y)=f(a,y) for any dummy D by these genuine shared guarded updates. That equality is likewise standard universal truth in M. This proof does not require altered recurrence guards to remain correct on unselected arbitrary z.

## 4. Lower bound on recursive support: every repair spreads to all K mirrors of one root

**Theorem.** In the comparison framework §1, any no-witness repair satisfying all literal definitions and the 12K genuine PIND instances of §2 must change at least K+1 actual recursive interpretations. In fact it must change an original source recursion and all its K separately formed mirrors.

Proof. If all 12 original recursive interpretations remain unchanged, every original later composition function is forced by its literal term equation from earlier symbols, beginning with fixed base arithmetic. By finite formation order, all original 119 interpretations unchanged. Then original Wshort(c,p*)=1 persists, contradicting no-witness. Hence there is an earliest changed **original** recursion f in original prior-formation order. All earlier original functions, including its constituents g,h0,h1,b and their dependency chains, remain unchanged: earlier recs by choice, earlier composition symbols forced by literal equations. This statement places no restriction on other recursive changes after f or mirrors.

Suppose some mirror f_j of f remains unchanged as an interpretation. Its value f_j(a,0,y) in the repaired model is exactly original f_M(a,y) by genuine standard equality in M. We show the **actual PIND antecedent** for φ_fj is true for every parameter a.

Base: unchanged original g/b satisfy the genuine original base guard everywhere by §3. Thus literal base equation forces repaired f(a,0)=g(a)=f_M(a,0)=unchanged mirror(a,0,0). For a positive child t, u=msp(t,1), assume inductive premise f*(a,u)=f_j(a,0,u)=f_M(a,u). The appropriate parity branch's value h_b(a,u,f*(a,u)) is exactly the original genuine proposed step, because earlier h unchanged and previous f on this hypothetical premise equals original value. Therefore bound at child t holds by §3. The genuine guarded Def2.2 equation forces repaired f(a,t) to this same value, exactly f_M(a,t) and unchanged mirror(a,0,t). The induction implication at y=0 tautological; legitimate even branch requires u≠0, true for positive even child. This proves the antecedent **in the repaired structure**, not by evaluating arbitrary changed previous values or by assuming full standard helper semantics after later modifications.

The stipulated PIND instance yields ∀y φ_fj(y;a), universally over a, so repaired f=f_M everywhere, contradiction to earliest change. Thus every one of its K mirrors **also changes somewhere**. Distinct formation codes give K+1 distinct changed recursion interpretations. QED.

No proof of L₂ or witness extraction assumption used; p* genuine external original failure comes from compactness and actual finite tries. This rules out any repair scheme that, on a fixed original elementary-standard universe with base arithmetic retained, aims to satisfy **every finite set of authentic PIND** using at most k changed recursive function interpretations for one fixed k independent of the set. Choose K≥k. The required finite set here is explicit actual equality induction syntax and is effective in k. It is not enough to move from parser to Stream or alter a bounded number of other helpers. No assumption of full PV theorem closure, external EF positivity, or rank certificate needed.

The result does not rule out repairs whose recursive support grows with the supplied finite PIND set, repairs changing base arithmetic, or models not obtained from an elementary genuine structure by such reinterpretation. Count does not imply a syntactic proof-length bound.

## 5. Matching repair for this exact finite family

The bound is sharp for the selected family, and shows an actual limited finite-PIND repair rather than impossibility of the whole finite set. Start with R678 construction changing only original Stream606, while all other original recursions and all earlier constituents retain genuine interpretations. Keep every mirror wrapper interpreted by its literal term equation; since wrappers depend only on earlier constituent functions, and those for every changed mirror remain unaffected by its own rec or descendants, these are well-defined. In fact in this particular Stream-only repair all original rec constituents remain unchanged (no later original recursion depends on Stream), so all wrappers remain genuine.

For each of the K mirror recursions of Stream set

    f_j*(e,p,D,y) := Stream*(e,p,y)  (independent of D).

Every literal bound/base/even/odd equation holds because wrapper g/h/b equal the actual Stream constituents and actual repaired Stream satisfies its own equations by R678. For all other original recs and their mirrors use genuine M interpretations, so all literal definitions hold. Recompute Final/Wshort as in R678; no modified mirror is a constituent of the original observer. Every φ equality is globally true: unchanged roots preserve old mirror values, changed Stream copies synchronized. Hence all 12K PIND instances pass even without invoking an induction argument in the model. The no-witness condition retains R678's proof. Exactly K+1 recursive interpretations differ, because original Stream at p* changes, as do each of its K mirrors at dummy0, and no others. Thus there is an actual model repair satisfying the entire chosen finite authenticated PIND family at precisely the lower-bound count. It still fails R678's explicit genuine open state-not-accept PIND at p*. It does not satisfy arbitrary other PIND matrices mentioning altered functions.

R670's extension lemma can add all remaining literal formed recursions/term functions on an elementary extension **preserving the present language**, so all selected mirror PIND, explicit failed PIND, and no-witness condition persist. This statement about extending definitions does not preserve a comparison support count against a separately fixed full genuine model for the additional functions; the exact K+1 count refers to the constructed finite original+mirror library and same initial domain.

## 6. Consequence for cofinal proof-sensitive model repair

There is now a quantitative, actual-source obstruction for any bounded-recursion-support modification approach to arbitrary finite genuine PIND sets, together with matching finite-set repair for this family. Literal-definition compactness alone cannot ensure all finite authenticated proofs are respected by changing just one or any fixed number of recursions. A successful repair across arbitrary finite PIND sets could synchronize an ever-growing collection (and may need an essentially global change in the full language). The mirror families do not obstruct that possibility; they demonstrate precisely why a finite-support argument cannot quietly remain uniform. Nor do they give a model of all induction: full PV includes R678's explicit failed state induction, and unknown mixed-formula induction interactions must be met.

Indeed if *every* finite subset of the complete actual PIND/induction/universal-proof requirements plus actual no-witness type had a model, compactness would furnish the desired full bare PV bad-type model (with exact arithmetic language). We have not proved that assertion, and the support lower bound does not contradict it. Its value is to quantify the change required as genuine finite proof obligations grow, with all 12 literal source recursions and actual guard dependencies charged. No new complexity-class independence claim.
