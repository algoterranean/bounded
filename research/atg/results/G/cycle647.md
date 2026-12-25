# G647 — Red-team of the PRA Ackermann-indexed finite-reply diagonal

Conditional on L644/Z649's verification of the actual universal PR-language presentation of classical first-order PRA and its fixed finite Herbrand/KPT extraction, the Ackermann clock iteration/time argument is valid. This memo independently checks the primitive-recursive cost bound, exact capped comparison and eventual dominance. It does not assert that arbitrary stronger-theory witnesses are PR, or that the earlier elementary-tower family settles PRA.

## 1. Each fixed primitive-recursive term has an ordinary PR runtime bound

Use the standard binary representation of ordinary numeric arguments (unary-size parameters supplied as actual words, whose lengths are read). For each fixed PR function, an ordinary deterministic implementation with PR running-time upper bound in the *numeric arguments* is built by structural induction on its PR definition:

* Zero, successor and projections have immediate PR bit-operation/representation bounds.
* Composition costs the sum of finitely many component computation and data-transfer costs, composed with component output functions; these are PR.
* For primitive recursion f(0,x)=g(x), f(n+1,x)=h(n,f(n,x),x), use an ordinary loop of n steps on the actual numeric argument. Its per-step costs have PR bounds in (j,f(j,x),x), and f(j,x) itself is PR by definition. The bounded sum of these costs through n, including copying the previous result, counters and loop control, is PR. For example output bit lengths are bounded by the corresponding numeric value plus one. The PR time argument does not assume an efficient algorithm for f.

Thus in terms of the **actual bit lengths** of arguments a PR runtime upper bound also exists: substitute numeric argument bounds at most 2^L for total length L into a monotone PR majorant of the numeric-time bound. Bounded maximization over finite numeric ranges yields such a majorant by PR closure. The fixed finite PR symbols appearing in a hypothetical proof's term list can be implemented by their fixed PR constructions. No Ackermann oracle, arbitrary recursive subroutine, or implicit efficient primitive operation is available in the native model.

Extract one fixed finite Herbrand/KPT disjunction from the **entire universally parameterized** sentence, not separate proofs for each m. Then k, the finite PR function definitions, interpreter and their runtime-majorant PR functions are fixed independent of m. If the actual proof theory only gives PR witnessing for a different quantifier prefix (e.g. Π₂ conservation alone), it does not supply this premise; see independent universalization audit.

## 2. Finite canonical reply costs remain PR

Choose the exact D word of length m and encode the fixed program/parameter by the explicit Cycle626 polynomial-time C(s,s,D) native compiler. The actual marked code e_m has length polynomial in m, and the program reconstructs that same literal table rather than invoking an efficiency-free recursion theorem. Actual chosen word representatives passed to the terms are fixed and reproduced; no full Ackermann value is part of e_m or initial data.

Induct on fixed stage number i≤k. Suppose the full actual earlier canonical transcript sizes, times to construct them, and accepting native times τ_j for j<i are bounded by a PR function B_(i−1)(m). The next term sees a tuple of polynomially bounded length in B_(i−1) and m, and has the fixed PR runtime bound from §1. Thus its actual computation time/output size have a PR majorant in m by composition. If the candidate is not Good, provide the fixed dummy reply. If Good, the actual native machine on its raw formula recomputes the earlier canonical prefix and accepts on the match, or an earlier duplicate. Earlier embedded simulations terminate by the same induction as Cycle626; it never attempts the current candidate's counterreply before accepting that candidate. Simulating those earlier actual native runs and computing their trace data takes polynomial overhead in their already bounded actual times and input lengths. The new accepting time τ_i, including the real ordinary-to-native interpreter overhead, is therefore bounded by a PR function in m. Once this τ_i exists, simulate its actual early accepting trace; the trace size, static width certificate, raw/marked data, elapsed word representative, and short capped comparison/counterreply cost are polynomial in actual τ_i, m and earlier sizes (comparator checked below). Their aggregate again has a PR bound B_i(m).

Since k is one fixed ordinary constant, composition of these finitely many PR bounds gives one PR majorant B(m) for all Good canonical τ_i and total explicit reply costs. No unbounded minimization is used to obtain this bound: simulating until halt is safe by finite earlier-stage induction, and its time is explicitly majorized. The runtime argument does not require all m to yield accepting *counterexamples to the chosen clock test*; each earlier reply is always a defined actual finite accepting trace, even if for a small m it does not yet refute the guard. Thus no circularity between comparator dominance and definition of replies. The bound is only for the finitely many canonical matched inputs, not for arbitrary off-family native runs.

## 3. Explicit Ackermann eventual domination of every unary PR time bound

Use A(0,n)=n+1, A(j+1,0)=A(j,1), A(j+1,n+1)=A(j,A(j+1,n)) and F_j(n)=A(j,n). Then

    F_(j+1)(n)=F_j^(n+1)(1),

where superscript counts function iterations. For each j, F_j is increasing in n and F_j(n)≥n+1, by induction and its iteration definition. Also F_(j+1)(n)≥F_j(n): after n iterations from 1 the input to the final F_j is ≥n+1≥n. For k≥2, F_k(n)≥2n+1 (in fact F_2(n)=2n+3).

Here is a direct proof of the domination fact needed. For a tuple x put M=max(1,x_1,...,x_r). Every PR function f has fixed integers k≥2,c≥1 such that

    f(x) ≤ F_k^c(M+c).                                              (1)

Initial functions satisfy this with small constants. For composition, choose common k,c dominating all constituent functions (monotonicity in k permits this). Inner outputs are ≤B=F_k^c(M+c), B≥M. The outer bound is ≤F_k^c(B+c)≤F_k^(2c)(B)=F_k^(3c)(M+c), since ≥+1 growth absorbs adding c within c iterations. Increasing the common c restores the form (1).

For primitive recursion, similarly bound g,h by common k,c. On input (n,x), put M=max(1,n,x). The initial result is ≤F_k^c(M+c). If B_j≥M+c bounds f(j,x), for j<n the next step is at most F_k^c(B_j+c)≤F_k^(2c)(B_j). Thus f(n,x)≤F_k^(c+2cn)(M+c), requiring only O(M) iterations of F_k from M+c, constants fixed. Choose fixed C sufficiently large; the iteration identity shows F_(k+1)(C M+C) dominates this: spend at most M+c iterations from 1 reaching M+c using ≥+1 growth, then enough remaining iterations for c+2cn. Finally C M+C ≤F_(k+1)^s(M+1) for some fixed s, using F_(k+1)(z)≥2z+1. Therefore f(n,x)≤F_(k+1)^(s+1)(M+1), again of form (1) after enlarging c. This proves the claim by PR formation induction.

Now any unary PR B(m) has bound (1) for fixed k,c. For m≥k+2, monotonicity gives A(m,m)=F_m(m)≥F_(k+2)(m)=F_(k+1)^(m+1)(1). The first m iterations reach at least 2^m, by ≥2x+1 growth. Hence the last iteration is at least F_(k+1)(2^m)=F_k^(2^m+1)(1). For all sufficiently large m the latter, after reaching m+c in at most m+c iterations and performing c further iterations, still has spare strictly increasing iterations. Consequently

    A(m,m) > F_k^c(m+c) ≥ B(m)

eventually. This is genuine eventual domination of every fixed unary PR bound, not a domination assertion for all total recursive functions or arbitrary proof languages.

By contrast Cycle642's earlier tower-height-m family d_0=1,d_(m+1)=2^d_m is itself PR (primitive recursion with PR exponentiation). It cannot dominate every unary PR cost: d_m+1 is PR and greater everywhere. The elementary reply argument in bounded arithmetic is sound but its domination premise does not extend automatically to PRA; the Ackermann-indexed formulation is a materially different honest clock family.

## 4. Exact capped comparator is polynomial in actual supplied unary parameter and elapsed time

For τ≥1 define C_τ(k,x)=min(τ,A(k,x)) for x≤τ. Fill a table for 0≤k≤m, 0≤x≤τ with

    C_τ(0,x)=min(τ,x+1),
    C_τ(k+1,0)=C_τ(k,1),
    C_τ(k+1,x+1)=C_τ(k,C_τ(k+1,x)).

This table is valid by row induction and within-row induction. In the last recurrence write y=A(k+1,x). If y<τ its exact value is retained. If y≥τ, the actual next A(k,y)≥y+1≥τ, and the capped recurrence uses the existing argument τ whose A(k,τ) also reaches the cap. Thus no information about how far above τ the previous value was is needed. All lookups have indices≤τ. For diagonal m≥τ, A(m,m)≥m+1≥τ, return the cap immediately; otherwise read C_τ(m,m). The m=0 case and τ=1 work with the same formulas; τ=0 can be guarded or handled separately.

There are O((m+1)(τ+1)) entries of O(log(τ+1)) bits. Even on a sequential work tape with scans for table lookups rather than random access, a polynomial number of scans of a polynomial-size table is polynomial in actual unary m and τ. In a flat word-length formulation these are the lengths of the actual supplied literal representatives, not the bit lengths of their potentially enormous binary numerical values. If someone instead uses binary τ with an explicit early trace to charge time, the checker must first reject a purported τ greater than the actual trace's physically supplied capacity/length (or otherwise prove a polynomial bound on it from supplied sizes) before allocating this table, including on malformed inputs. With the stated supplied **unary** τ no such hidden cost exists.

Once a=min(τ,A(m,m)) is known, compute min(τ,(n+2)^a) by capped multiplication or repeated squaring. If A(m,m)<τ then a is exact; otherwise a=τ and since n+2≥2 its power reaches the cap, as does the actual Ackermann-degree power. Thus equality to τ is precisely the ordinary numeric predicate τ≤(n+2)^{A(m,m)}. No part of the full Ackermann value or huge padded clock trace is supplied. All operations are PR, indeed polynomial in actual supplied data under the unary convention; the resulting open predicate can use the fixed PR-language implementation if the intended universal presentation is established.

## 5. Review outcome and theorem scope

For the honest early accepting trace formulation, each fixed standard m determines a fixed finite polynomial exponent A(m,m); these degrees are cofinal. From §3, select m large after the fixed hypothetical proof so A(m,m)>B(m)≥τ_i for all its actual Good canonical candidates. Then (n_i+2)^{A(m,m)}≥2^{A(m,m)}>τ_i, and every genuine early accepting trace satisfies the exact comparator, refuting each Good KPT matrix; non-Good candidates already fail. This is the same sound finite diagonal structure as Cycle626, with PR cost majorized by a genuinely faster succinct-index family.

No substantive PR-cost, capped-lookup, dominance or circularity gap is found conditional on the exact universal PRA fixed-witness extraction. Full standard truth equivalent to P≠NP depends on the unchanged genuinely verified search language and clocks; implication to stronger/higher proof theories requires their own witnessing theorem, not merely arithmetic soundness or Π₂ conservation. No inference of original fixed L₂ nonproof, ordinary-exponent PRA nonproof, IΣ₁/PA/ZFC independence, arbitrary logically equivalent encodings, or publication novelty is made here.
