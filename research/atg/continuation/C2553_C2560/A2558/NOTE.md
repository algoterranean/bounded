# A2558 — Sharp quantifier elimination and actual length/PIND extension of compact-summary theory

**Status:** the restricted genuine TT-prefix independence theorem now survives an actual sharply bounded induction extension in the precisely specified summarized-local word language. This is a genuine non-universal scheme on the reduct, embedded in a true universal expanded theory, NOT ordinary PV₁, ordinary Buss S₂⁰, S₂¹, unrestricted successor induction or full comprehension. Five Lean component checks and actual native-code controls. No push.

## 1. Sharp formula and short witness closure

Start with A2550's summarized-local word language L₀: functions may have arbitrary global compact summaries and local/subpolynomial bit decoders, polynomial output length, arbitrary standard-interpreted relation symbols. Interpret numeric variables using canonical binary numerals (separate numeric sort or explicit Num guard on the word sort). Unary length-witness parameters and literal gate code remain general words. Use a relative sharply bounded class: quantifiers range over canonical i≤|t(x)| for a word term t, or more generally any specified canonical numerical bound B(x) known externally polynomial in total input bit length N+2. This is the exact short-index property, not arbitrary bounds given as long binary numbers.

Every such i has binary code length O(log(N+2)); PRED and comparison may be evaluated globally but their relevant outputs on these indices are short. For a fixed sharp formula ψ, its truth is a one-bit value regardless of complexity. If base symbols and predicates are FP, brute force at each fixed nesting of these numerical bounds is polynomial time, since ranges polynomial in original N and fixed subterm output lengths polynomial. If some relations/global summaries arbitrary total interpretations, actual truth and least witnesses still exist (finite ranges), but need not be FP. In either case truth and least witness symbols are allowed by A2550's compact summary condition.

### Actual universal definitions and equivalence in models

Adjoin, for each formula ψ in the selected sharp class, actual Boolean word E_ψ(x) equal to 1 iff ψ is true in the standard interpreted structure. For each existential sharp node β(x)=∃i≤B(x) ψ(x,i), add W_β(x), actual least canonical witnessing index if it exists, otherwise sentinel B+1 (always short). Add universal Boolean-range and truth equations for atomic formulas, negation, conjunction, other Boolean connectives. In atomic case equation E_α=1 iff α uses original atomic relation directly; it does not convert arbitrary relation oracle into a long-output function. For existential node use literal universal closures of qf clauses

    E_β(x)=1 → Bound(W_β,x) ∧ E_ψ(x,W_β)=1
    Bound(i,x) ∧ E_ψ(x,i)=1 → E_β(x)=1
    E_β(x)=1 ∧ Bound(i,x) ∧ i<W_β(x) → E_ψ(x,i)=0 .

Here Bound includes canonical-number guard. Universal quantifier is eliminated by negation of the corresponding existential negation. Include obvious standard-true universal facts that actual Boolean constants 0,1 are distinct, numeric comparisons/predecessors have intended graph properties, and length terms give canonical bounds. These are all expressible in the selected expanded vocabulary; relation symbols only are sufficient for comparisons.

The first two clauses give a genuine first-order proof of E_β=1 iff ∃i≤B E_ψ(x,i)=1, no induction and no appeal to standard truth inside arbitrary models. Recursing over syntax and using atomic/Boolean clauses proves literal equivalence E_φ=1 ↔ φ in every model of the expanded universal theory. The minimality clause is stronger than needed for truth elimination but supports induction boundaries below. This is a real universal graph-law elimination of the sharp quantifiers, not merely introducing a semantic predicate and claiming arbitrary-model equivalence.

### Staged expansion avoids circularity

Take L_{j+1} adding truth and least-witness symbols for all sharp formulas of L_j, together with first-failure symbols in §2. Use their actual standard interpretations. L_ω=union of finite stages; every fixed formula uses only finitely many symbols and belongs to some stage. The enlarged vocabulary may be countably infinite or a union over the chosen base language; any first-order proof/term tree uses finitely many symbols. All new symbols are short-valued, hence summarized-local under A2550. In FP base setting they are actual FP by finite enumeration with fixed nesting; in noncomputable base setting they are arbitrary total short functions and the Herbrand argument remains existential. No uniform FP evaluation over *unbounded syntactic formula depth supplied as variable input* is claimed.

## 2. Length-bounded ordinary induction from short first failure

For each selected sharp φ(i,x) and polynomial numerical bound B(x), let actual m(x) be the first canonical i≤B at which φ fails, otherwise sentinel B+1. This is O(log N) output, globally computed once. Include truth E_φ from §1. Add standard-true universal qf clauses

    Bound(j,x) ∧ E_φ(j,x)=0 →
       Bound(m,x) ∧ m≤j ∧ E_φ(m,x)=0 ;
    Bound(i,x) ∧ i<m → E_φ(i,x)=1 .

Also actual canonical predecessor/zero/successor graph laws on the selected index interval: if 0<m≤B, pred(m)<m and pred(m)<B and succ(pred(m))=m, pred canonical and nonnegative. Standard predecessor/successor as word operations admit summarized-local decoders (first trailing one/zero location is a short global summary; binary output bits change in a described interval). Or use bounded short-output variants restricted to the specific index interval. No assumption of unrestricted additive/multiplicative output functions.

**Induction derivation in every model of the universal graph clauses.** Suppose φ(0,x), and for every canonical i<B, φ(i,x)⇒φ(i+1,x). If failure at some j≤B, truth elimination and first clause supply m≤j with φ(m,x) false. If m=0 contradict base. Otherwise predecessor i<m has φ(i,x) by second clause, and i<B so induction premise gives φ(m,x), contradiction. Thus every canonical i≤B satisfies φ. This is a proof from genuine finite universal axioms for the actual chosen φ, without already assuming an induction axiom. Lean bounded_ind_from_least checks the finite reasoning core on abstract predicate/index; object-language proof is the displayed derivation.

This validates the scheme of **length-/externally polynomial-numerical-bounded successor induction for sharp formulas** in the reduct, not ordinary successor induction for arbitrary internal numeric bounds.

## 3. Full canonical sharply bounded PIND via prefix-cut laws

For arbitrary canonical binary numeral u, put L=|u| (its bitlength). Define actual cut(u,j)=floor(u/2^{L-j}) for 0≤j≤L (prefix consisting of first j most significant bits, zero at j=0); use a fixed default for malformed inputs/index. On actual canonical words this map admits a summarized-local decoder: min/clamp j to L is short global metadata; output is a slice of the actual word, length j except representation of zero. If base convention includes arbitrary word inputs, a short global canonical-validity flag can choose zero default for them. half(u) is a bit shift. Include actual standard-true universal graph laws for canonical u and j<L:

    cut(u,0)=0 ;
    cut(u,L)=u ;
    half(cut(u,j+1)) = cut(u,j) .

These identities are true of the real prefix operation; no proof by assuming PIND in the model. Length-bounded interval and canonical predecessor clauses ensure the adjacent-index version at a first nonzero failure as in §2.

For any sharp formula φ(u,x) in the staged language, the predicate ψ(j,u,x)=φ(cut(u,j),x) is still sharp (fixed term substitution, all relevant ranges remain polynomial). Use §§1–2 for ψ with B=L. Suppose φ(0,x) and ∀ canonical v (φ(half(v),x)⇒φ(v,x)). Then base of ψ by cut zero; if ψ(j) then ψ(j+1) by actual half identity and PIND premise. Length-bounded induction yields ψ(L), equivalently φ(u,x). Since u arbitrary canonical, this is the whole **sharply bounded/Σ₀ᵇ-style PIND scheme** over the specified word/numerical vocabulary. Alternatively choose actual first failed prefix index m≤L and reflect φ at shorter prefix exactly as §2. Unlike least failing *numerical value* below u, the index is bounded by its bit length, hence short. Lean pind_from_prefix verifies the actual graph-law derivation. The earlier local universal theory has thus been extended to a genuine inductive reduct.

## 4. Precise nonproof theorem for the reduct

Let U be the true universal theory of the staged L_ω with the graph clauses above, actual relation Target(a,y) saying y valid literal M=n^{k+1} prefix, Hit_k(a,c,y) saying actual legal size≤n^k circuit code c has y as first M output bits, n=|a| canonical unary witness. Guard small n as usual; target sentence

    ∀a ∃y ∀c [Target(a,y) ∧ ¬Hit_k(a,c,y)]

is true in standard arithmetic for sufficiently large n by counting actual descriptors O(n^k log n)<M bits. Relation symbols only; no hidden unrestricted output-function oracle. All stage additions are short or summarized-local, so A2550 Herbrand nonproof theorem applies to U. Standard truth also rules out proving its negation. Hence missing-prefix statement independent of U.

Now let T₀ be the reduct language including the original relations, any actual true universal axioms of that language, and add all the selected length-bounded sharp IND / sharp PIND schemas as non-universal axioms. Every axiom is provable in U by §§1–3 (use additional expansion symbols in their proofs). If T₀ with these induction schemes proved missing-prefix sentence, so would U, contradiction. Conversely standard structure satisfies T₀ and missing-prefix, so no refutation. Thus **independence survives this actual induction extension**, not just universal axioms. Equivalent model statement: a model of U with missing-prefix false exists by completeness; its reduct satisfies the designated genuine inductive scheme. No identification with full PV or ordinary P vs NP statement. This does not establish an independence result about P≠NP itself.

### Named-theory calibration and exact missing boundary

This is a restricted Σ₀ᵇ-PIND language fragment, explicitly defined above, analogous to sharply bounded polynomial induction in Buss' hierarchy. See Buss [thesis, Foundations of Bounded Arithmetic](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/BAthesis/Buss_Thesis_OCR.pdf), and [Feasibility of primality in bounded arithmetic, §2.1](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/feasibility-of-primality-in-bounded-arithmetic/18A1BD004161C115D21E117A20B0B172) for BASIC and sharp bounded quantifier/PIND nomenclature. No label of ordinary S₂⁰ is asserted: the original Buss arithmetic language contains unrestricted addition/multiplication word-valued functions and associated BASIC axioms. We have not proved that arbitrary actual outputs of these full long-word operations on compact arguments remain compact-summary-local, nor that the whole named theory and target formula embed. Some small arithmetic fragments (successor/predecessor, half, length, prefix/slices, Boolean/short comparisons, length-based smash with a one-hot output) are allowed by explicit local summaries, and arbitrary true universal compatible axioms can be adjoined. Unrestricted numeric + and × may be used as relation symbols without silently acquiring long output term functions. This is not equivalent to the standard language of those named arithmetic theories.

- Ordinary full numeric IND on 0≤i≤u may require a least failing **long** word, not a short index; our argument gives it only on externally polynomial numerical ranges or additional separately proved compact-selector instances. Sharp formulas alone do not make a long least numerical witness compact.
- Full Σ₁ᵇ-PIND has existential witnesses potentially as long as a polynomial in input word length, not logarithmic-size indices. Even one general bounded existential truth bit is short, but its universal graph correctness in arbitrary models needs an actual witness function for the long existential; summary-locality of that function is not automatic. Thus no full S₂¹ induction.
- Full sharp comprehension would collect one truth bit for each index into a long word. Each individual truth decision may be short but the collection can have high output-bit complexity; it does not follow from short truth symbols. If a shared global compact summary and local decoder for the comprehension map are independently supplied, that particular function may be admitted, not a blanket comprehension schema.
- Unrestricted universal/full arithmetic induction and all LPV word-producing FP functions are not covered. Extra relation symbols and short tests do not replace long witness/word functions. This is the distinction relevant to Oliveira 5.3 full PV proof source, which remains open here.

## 5. Verification

SharpInd.lean pinned Lean 4.26.0: 5 printed component audits (1 axiom-free), no sorryAx. Existential and universal sharp truth elimination from actual witness graph clauses, recursive finite firstFalse algorithm with exact least/none specification, interval induction from first failure, PIND from supplied actual prefix laws. Asymptotic local class and Herbrand theorem from A2550 external mathematics; no full named bounded-arithmetic syntax/model encoded in this module.

controls.py: actual native literal ROOT2527 gate parser and A2542 compact history-ROM builder; 896 actual adaptive sharp-source/preimage bits, 4 memoized repeated replies. Ordinary nested sharp predicate and least failing prefix-index summaries scan actual literal code words (leading numeric marker), not invented Val; compact Teacher compiles from actual short indices and earlier literal codes. 510 exhaustive finite short-range/first-failure predicates, 50,844 actual canonical code-prefix halving identities across source rounds. First failed prefix index varies (e.g. 137 and 29), retaining real first-failure boundary rather than fixed trivial zero. All gate code readbacks pass; log records actual lengths. Controls not proof of full standard BASIC or arbitrary PIND.

No novelty priority claimed for definitional expansion and first-failure induction (classical logical techniques). Specific contribution is their actual compact-summary-language compatibility and reduct independence of literal circuit-prefix assertion. No commits/pushes, no new ordinary P vs NP independence theorem.
