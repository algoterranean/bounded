# L740 — Authentic strict binary length and finite bad-type length cuts

**Recovered paper report after overnight cloud stop, from the original completed audited Loop63 theorem.** Dependencies L692, L612, R614, Cycle618, L732, Z737, G735. No new theorem or whole-stage SAT claim.

## 1. Strict binary length is an authentic open consequence

Write h(x)=msp(x,1), L(x)=len(x), 1=S0, 2=S1, x<y=(x≤y∧x≠y). Work in the chosen Jeřábek numeric PV₁ with actual H elementary arithmetic/order helpers of L692, actual parity x=2h(x) or S(2h(x)), and positive length relation L(x)=S L(h(x)), L(0)=0. See [Jeřábek Def2.1, Appendix A.3–A.4](https://users.math.cas.cz/~jerabek/papers/t02.pdf#page=14). These are genuine bare theorem consequences, not arbitrary standard arithmetic truth.

Use actual open PIND on A(x): L(x)≤x ∧ (2<x⇒L(x)<x). Base x=0. For x≠0 assume A(u) for u=h(x). L(x)=S L(u)≤u+1. If u=0, positive child x=1, L(x)=1. If u=1, x=2 or3 with L(x)=2, both weak and strict conditional hold. Otherwise u≥2 by discrete nonnegative total order. Then L(x)≤u+1<2u≤x (addition monotonicity and actual parity). Thus one genuine open PIND establishes A for all x, including nonstandard. In explicit universal U, use actual T_A transition finder theorem of L692 and same genuine parent-step proof; no external induction over nonstandard lengths.

Convenient universal open redundant matrices:
- L740.length_weak: L(x)≤x;
- L740.length_strict: 2<x⇒L(x)<x;
- L740.len_neq_large: (x≠0∧x≠1∧x≠2)⇒x≠L(x).

Last follows from elementary discrete-order split x≤2⇒x=0,1,2. Equality-only form applies to earlier G735 chart with atom322 c=L(c) true and c=0,1,2 atoms324,234,115 all false: no such valuation can extend to a genuine full PV model, even nonstandard. Conditional registration may cite this paper theorem and exact substitution x=c; not a machine proof object.

## 2. Actual marked validity imposes minimum length

Let V(e)=ValidShort606(e)=1. R614's reviewed exact actual parser proof gives e>0, positive unary header q=Q606(e), raw length R=RawLen606(e)=Pred606(L(e)), and actual all36q table-format identity
    R=q+1+36q(L(q+1)+12).
This is the exact unchanged native marked encoding. e>0 implies L(e)>0 by H len-zero-only, and actual L612 predecessor gives L(e)=S(R). Validity gives q≥1, so q+1≥2. L(q+1)≥2: length0 implies zero; length1 on positive x implies half length0 by successor injectivity and actual length equation, hence half0 and odd child1, contradiction. Actual nonnegative ordered semiring monotonicity yields R≥2+36·14=506, so L(e)≥507.
    
    L740.valid_minlen: V(e)⇒507≤L(e).

Conservative if additional convention requires q≥2; actual q1 table format gives marked507. In particular
    L740.valid_small: V(e)⇒(e≠0∧e≠1∧e≠2).
Alternatively finite actual Valid checks for numerals 0,1,2 suffice: actual nonzero e/positive header factors fail. Combined with strict length gives V(e)⇒L(e)<e. No actual massive row scan or arbitrary standard truth root assumed for these consequences.

## 3. Fixed finite length-case proof

Fix ordinary N≥0; all constants below fixed numerals with finite arithmetic terms provably equal, no variable total exponent or proof-size bound. Define one finite open formula

    D_N(x) := ∧_{j=0}^N (L(x)≤j ⇒ ∨_{a=0}^{2^j−1} x=bar a).

Actual open PIND: base0 satisfies every finite disjunction. Positive child x of u=h(x) has L(x)=S L(u). j=0 antecedent impossible by length positivity. For j≥1 with L(x)≤j, get L(u)≤j−1 by discrete order; parent conjunct yields u among listed numerals a<2^(j−1). In each case actual parity yields x=2a or2a+1 in the listed child range. Each fixed arithmetic identity follows by finite actual numeral unrolling. Thus all child conjuncts hold. The one PIND (or T_{D_N} and same proof in U) proves the genuine universal open root
    L740.len_cases_N: L(x)≤N⇒∨_{a<2^N} x=bar a.
The formula and proof can be enormous and all symbols are charged. Each ordinary N gives an actual proof schema instance, not induction on unknown N or exponent totality.

## 4. Every fixed length cut is forced under standard L₂ truth

Write B(e,p)=Wshort606(e,p)=1, the actual reviewed Good/native miss at unchanged Q=(n+2)^2. Assume every standard valid e has a genuine failure p (in particular standard P≠NP⇒L₂ as established). For fixed N examine all finitely many integers a<2^N. If invalid, use exact concrete Valid computation to prove ¬V(bar a). Otherwise enumerate p until actual B(a,p); termination by truth. Take p_a a genuine witness. For these specific reviewed actual guard-fitting Wshort/Valid functions, finite unrolling on closed numerals (actual parent paths, finite arithmetic/guards, reviewed helper proofs) provides genuine finite bare proof of B(bar a,bar p_a). This is not canonical closure of arbitrary underdetermined overbound recursive symbols and no global truth oracle. No claim efficient search or machine proof files.

Set P_N(c)=∧_{valid a<2^N} ¬B(c,bar p_a), actual closed numeral exclusion terms. Suppose V(c)∧P_N(c) and L(c)≤N. D_N gives finite cases c=bar a. Invalid cases contradict ¬V(bar a); valid cases contradict B(bar a,bar p_a) by equality substitution and actual exclusion. Thus
    T ⊢ ∀c [(V(c)∧P_N(c))⇒N<L(c)].
Empty valid list means no P_N needed (e.g. N≤506). Each fixed p_a exclusion eventually arrives by R702 fairness. This implication is a genuine theorem; if no shortcut theorem admitted in original U, compactness/Herbrand over complete universal U yields finitely many actual source ground instances, equality/congruence and actual Boolean roots deriving the cut. Effective finite proof or contradiction search eventually finds it; no asserted polynomial bound or particular current stage. Shortcut admission requires genuine proof, not hash-based standard truth assertion.

Consequently in any genuine complete bare bad-type model under standard L₂ truth, L(c)>N every ordinary N. Every fixed bound eventually forced in nested fair complete actual U stages. Strict length forces c above them too. If true standard FP refuter r exists, choose genuine guard-total clipped formed implementation (Z737/L732); closed computations r(bar a)=bar p and actual B(bar a,bar p) finitely provable for each valid a. Same argument with one exclusion ¬B(c,r(c)) proves
    T ⊢ ∀c[(V(c)∧¬B(c,r(c)))⇒N<L(c)]
for every fixed ordinary N, without universal Correct(r). This single-exclusion type plus all cuts is consistent iff Correct(r) not provable, since each cut is a consequence. This does not establish such noncertification or a model.

Z745 independently sharpens actual validity proof: Q=Prefix>0 and L(c)=q+2+36q(L(Sq)+12). For fixed N, q≤N gives L(c)≤E_N=N+2+36N(L(SN)+12) by genuine monotonicity. Length-cut E_N then forces q>N (also Prefix>N) for every standard N in genuine all-term bad model; fair stages eventually force such thresholds. No finite ordinary q possible in eventual model under true L₂. Standard threshold507 alone does not force nonstandardness.

Adding every standard cut under standard L₂ truth is redundant to full PI203/L700 bad type, hence exact strengthened criterion: all-stage coherent genuine supports imply bare nonproof; genuine bad model gives such supports. Shape constraints alone never guarantee full source/induction or future exclusions. The standard-true selector may fail in a genuine nonstandard model only if its actual correctness is not certified; standard native completion is stronger NoRef₂ (L732). No cofinal consistency, fixed quadratic nonproof or independence theorem.
