# R1725 — Fixed-standard-degree coNP models: finite-advice elimination on robust windows and exact polynomial-cut criterion

## Result and calibration

The principal new positive route is a finite-advice elimination lemma:

    UNSAT ∈ r.o.(NP/O(1))   ⇒   UNSAT ∈ r.o.NP

for one fixed nondeterministic verifier on a fully paddable UNSAT encoding, with a fixed finite advice alphabet and correctness on arbitrarily wide polynomial length windows. In particular actual coNP⊆NP/O(1) suffices. The proof certifies all unsafe advice labels by genuine satisfying assignments and false accepted negative certificates, and uses a minimal robust maximum of their number. No assumption actual NP=coNP.

This yields an actual fixed **externally standard** degree positive model of parameterized coNP verification in a full polynomial-length cut, even a model of T₂ plus the true universally bounded theory, as detailed below. Under actual NP≠coNP the resulting exact fixed-degree verifier sentence is independent of those sound theories. No new internal-degree trick.

**Credibility caveat:** actual global coNP⊆NP/O(1) implies PH collapses to the Boolean hierarchy (Jerábek, Theorem3.6 in Cook–Krajíček 2007), hence conflicts with PH noncollapse and is not a commonly accepted conjecture. The robust-only variant is weaker, not known true or a consensus assumption. SAT∈r.o.P is another sufficient hypothesis from the existing C1121 route; it too is not established. The new theorem is an implication between meaningful known complexity notions, not an assertion of their plausibility or a solution under bare P≠NP.

## 1. Primary context and exact constant-advice lemma

Fortnow and Santhanam, *Robust Simulations and Significant Separations*, [arXiv:1012.2034](https://arxiv.org/abs/1012.2034), [author/institution PDF](https://www.research.ed.ac.uk/files/17928480/Fortnow_Santhanam_2011_Robust_Simulations_and_Significant_Separations.pdf), defines robust simulation by one fixed L′ agreeing with target L on [m,m^k] for every fixed k and infinitely many m. Robustly often is stronger than infinitely often and weaker than almost everywhere. Their closure/collapse work is the antecedent, not new here.

Cook and Krajíček, *Consequences of the Provability of NP⊆P/poly*, JSL 72(4), 2007, [primary author PDF](https://www.karlin.mff.cuni.cz/~krajicek/steve.pdf), Definition/eq(7–8) and Theorem3.4 p1357: universal VPV proves NP⊆P/poly iff it proves coNP⊆NP/O(1). In their Theorem3.6 p1359 (credited to Jerábek), actual coNP⊆NP/O(1) implies PH=BH. Proof uses existence of safe advice labels, checking their soundness with a coNP test (eq13 p1360). They distinguish advice of constant bits from O(log n) (Thm5.2; p1364), and discuss finite-advice proof systems §6. The robust-window argument below removes the need for that global/coNP safety test, only on selected windows, by certifying the maximal finite number of unsafe labels. No exact identical robust-advice implication found in the searched primary literature; methods relate transparently to Jerábek's label analysis and Fortnow–Santhanam robust windows.

### R1725.1 — A finite robust-color lemma

Let c:N→{0,…,r} be any finite coloring and W⊆N a robust set, i.e. arbitrarily large interval bases m with [m,m^k]⊆W for every fixed k. Then there are a fixed b∈{0,…,r}, d≥1 and threshold N₀ such that:

(i) W_b={n∈W : c(n)≤b} is robust;
(ii) for every n≥N₀ with [n,n^d]⊆W_b, some ℓ∈[n,n^d] has c(ℓ)=b.

Proof. Take the least b with W_b robust (exists at r). If b=0, take d=1,N₀=1. Otherwise W_{b−1} not robust, so there is fixed d and threshold N₀ beyond which no [n,n^d] is contained in W_{b−1}. For any such interval in W_b, a point outside W_{b−1} is precisely one of color b. ∎

This elementary selection is important: choosing the globally maximal color that occurs infinitely often is insufficient because its occurrences may have superpolynomial gaps. Robustness rather than isolated lengths supplies the correct closure scale.

### R1725.2 — Eliminate finite advice robustly often

Use a fixed fully paddable encoding of raw CNFs, e.g. marked canonical raw F followed by an unambiguous delimiter and irrelevant zero padding, where from raw word F one can form exactly any length ℓ≥|F|+2 (adjust fixed additive framing if needed) preserving actual SAT and assignment projection/lift. Constant-advice complexity inclusion is applied directly to this padded coNP language, avoiding dependence on the varying reduction output length.

Suppose R_i(H,z) for i=1,…,r is a fixed finite NP verifier family, all potential z explicitly bounded by a common fixed polynomial in |H|, and a robust set W of lengths where at least one label is correct on every legal input of that length (indeed fully correct if ordinary advised language). Define the color b(ℓ) as the number of *unsafe* labels i for which there is an actual satisfiable legal length-ℓ H and an actually accepted bounded certificate z with R_i(H,z). On W at least one label is correct, so b(ℓ)≤r−1. Wrong-but-sound incomplete labels are not counted as unsafe. Apply R1725.1 to W and b, obtaining fixed b*,d,N₀ and robust W_*⊆W with at most b* unsafe labels.

Define a fixed unadvised NP verifier V for raw UNSAT, on input F of length n:
1. Guess a unary length ℓ∈[n+2,(n+2)^d] and form actual Pad(F,ℓ); if d=1 interval single point n+2.
2. Guess b* distinct labels i_j and for each a legal length-ℓ formula H_j, actual satisfying assignment w_j, and actual bounded certificate z_j accepted by R_{i_j}(H_j,z_j). Check all fields. Thus each excluded label is genuinely unsafe at that scale.
3. Guess a label i outside the b* excluded labels and actual bounded certificate z with R_i(Pad(F,ℓ),z). Accept iff every check passes. No external oracle determining the number of unsafe labels is used. All guessed strings explicitly bounded by a fixed polynomial in n, since b*,r,d fixed and ℓ≤(n+2)^d.

For any n≥N₀ such that [n+2,(n+2)^d]⊆W_*, every potentially accepted ℓ has at most b* unsafe labels. If step2 passes, the excluded labels exhaust all unsafe labels at that ℓ. Hence remaining i safe and accepted padded F genuinely UNSAT. If F is UNSAT, the color lemma gives some allowed ℓ with exactly b* unsafe labels. Choose actual witnesses/satisfying assignments for those unsafe labels, then choose a correct label at ℓ (exists because ℓ∈W; not unsafe) and its accepted cert for padded F. V accepts. Thus V correct on every input of length n, including explicit rejection of malformed raw formulas.

For every k choose arbitrarily large m with [m,m^{2d(k+1)}]⊆W_* and m≥N₀. For all n∈[m,m^k], the tested [n+2,(n+2)^d] lies inside [m,m^{2d(k+1)}]. V therefore correct on that entire window. This is exactly UNSAT∈r.o.NP, with one fixed program. In particular a robust constant-advice simulation of a paddable coNP-complete language is no stronger than its robust unadvised NP simulation. Standard NP inclusion conversely implies trivial advice. The proof makes no claim of global soundness of V on standard lengths outside selected windows; those lengths may have more unsafe labels and may admit bad certs. ∎

A prefix-correct parameterized version can use unary advice base a=1^m and choose ℓ≥max(n+2,|a|), ℓ≤(n+|a|+2)^d to handle smaller inputs. Note the finite number of advice labels is essential to choose one external b*; for O(log n) advice the number of unsafe labels can diverge and this proof does not yield a fixed b*. Guessing a count without verified maximality is unsound.

## 2. Transfer to the literal fixed-standard-degree positive model

Let R be the fixed NP verifier for UNSAT from §1 (or any other robust NP simulator). Fix actual standard deterministic program for R on paired input (padded raw formula, explicit guessed certificate), fixed FP padding, and fixed ordinary genuine accepting trace constructor/extractor as D1692/G1693/L1694. For each q choose increasing m_q with R correct on all lengths [m_q,m_q^{q+2}] (for exact codec padding choose slightly wider exponent to absorb fixed polynomials). Let U be actual elementary ultrapower of N on these rows. Let n=[m_q] be infinite and a=[1^{m_q}]. Take full principal polynomial-length cut

    M={w∈U : |w|≤n^j for some external standard j}.

M is an arithmetic initial substructure closed under all fixed FP functions. For each bounded LPV formula with parameters in M, truth agrees with U by induction on formula syntax: every bounded variable ranges below an actual represented term value in M, hence the full range in U lies in M. Thus M satisfies every true universal closure of a bounded formula, including the usual T₂ axioms in their corresponding ordinary LPV translations. Nothing is claimed for unbounded induction or arbitrary non-full hulls.

Use one parameterized fixed verifier W(a,F,z): pad F to length ℓ at least n and at least |F|+2, with polynomial overhead in |F|+|a|; run the fixed R on this padded formula and supplied certificate, explicitly rejecting malformed or excessive guesses. For any represented F, padded length ≤n^j externally and ≥n, so coordinatewise eventually in selected robust window. In U true UNSAT on this F corresponds to existence of an accepted bounded certificate; all actual satisfying assignments and all polynomially bounded cert/trace data have lengths polynomial in |F|+|a|, hence represented in M. Thus internal SAT and bounded-verifier answers agree with ambient U. Positive soundness for ANY accepted trace follows fixed-code local projection and R correctness on these padded lengths, regardless of runtime cap: W itself explicitly verifies certificate width and exact padding. Negative completeness actual accepting record has length bounded by one fixed EXTERNAL standard polynomial in |F|+|a| (including trace overhead, fixed code). Absorb coefficients into exponent with base plus 2. Hence M satisfies N_k^safe for some external standard k, with fixed genuine program e and nonstandard data parameter a. Native finite table proof version uses the same fixed compiler/loader interfaces described in preceding cycles, not an arbitrary semantic equivalence of historical record encodings.

This is the customary parameterized fixed-degree complexity assertion of Krajíček 1998 ([author PDF](https://www.karlin.mff.cuni.cz/~krajicek/pv.pdf), pp1–2), unlike KP90 p204's variable-degree cofinal model warning. In particular internal UNSAT has a fixed strict Σ₁ᵇ defining formula with represented parameter a and one standard-degree polynomial word bound; ordinary fixed SAT completeness reductions imply NP(M)=coNP(M) as parameterized definability classes for conventional raw encoding.

Under actual NP≠coNP, for each specified external k the same standard truth assertion N_k^safe is false in N: fixed standard witnesses e,p would give ordinary polynomial UNSAT verification. Therefore it is unprovable in every sound theory under discussion; for the k produced above, M excludes proof of its negation even in T₂+true universal bounded theory. No negative-model assumption (OWF etc.) is needed in the actual NP≠coNP truth branch. If wanting independence without assuming actual NP≠coNP, earlier ROOT1711/AIOWF negative model gives it over TPV/PV, but not necessarily T₂ or true universal bounded theories. The model produces *some* external degree k, not all prescribed k. ∎

## 3. Exact window criterion and QBPoly coNP analogue for full polynomial cuts

**Definition (short prefix uniform certificates).** There is one fixed FP verifier V(F,p,z) and fixed external c,d such that for every k arbitrarily large m admit an actual parameter p_m with |p_m|≤m^c, and for every actual legal |F|≤m^k,

    UNSAT(F) ↔ ∃z [|z|≤(|F|+|p_m|+2)^d ∧ V(F,p_m,z)].

V need not be globally sound outside the promised prefix. Replace it by the same verifier with explicit bound check, so in the promised prefix every accepted record is sound without consulting the later outer bound. The robust NP hypothesis of §2 implies this by padding to m, p_m=1^m. Conversely this prefix condition directly supplies the full-cut positive fixed-degree model above without padding, using a fixed actual trace builder.

**Theorem R1725.3 (necessity as well).** Suppose some exact N_k^safe holds in a full polynomial-length cut of an actual standard ultrapower at infinite scale n=[n_i] with all standard powers n^j allowed. Pack its represented e,p into a single advice word a, whose length≤n^c externally. View its accepted bounded histories as a fixed FP local-check predicate V(F,a,z′) whose witness z′ contains genuine supplied cert and explicit history, capped by fixed polynomial in |F|+|a|. For any fixed q, the statement of bounded correctness for **all |F|≤n^q** is bounded first-order with a,n (materialize the input length capacity by an actual feasible marker of length n^q). Internal SAT is absolute and accepted witness bounds are actual polynomial word bounds. Hence bounded absoluteness gives truth in ambient ultrapower; Łoś gives cofinally/in the ultrafilter standard rows with prefix correctness and advice ≤n_i^c. In particular arbitrarily large standard scales satisfy the short prefix condition. Thus exact equivalence for this specified class of full cut models. No necessity for arbitrary non-full submodels of TPV.

The bounded SAT positives and negative certificate widths matter: taking an arbitrary proof-size degree as numerical cap with no represented explicit record bound would not justify this bounded absoluteness step. N_k^safe includes full explicit accepted record bound; old unbounded soundness can be reduced to a bounded cap in the standard windows, as above, for the new fixed verifier.

**QBPoly_NCO analogue.** Under actual NP≠coNP, for each ordinary actual fixed V,d and finite advice a there exists a least legal input length λ(a) where bounded V fails to recognize UNSAT exactly (either accepts an actual SAT formula or lacks every bounded negative proof for an actual UNSAT formula). If no failure, fixed a would certify ordinary NP=coNP. The following are equivalent for some fixed V,d:

(1) no fixed polynomial q bounds λ(a)≤(|a|+2)^q for all actual a;
(2) the short prefix certificate condition above for that verifier/degree, with some fixed c (possibly rebase m=|a|+2).

For (1) select a_j with λ(a_j)>(|a_j|+2)^j. The lengths of advice are unbounded on a subsequence, else finite advice repeats for unbounded j giving ordinary correctness forever, contradict NP≠coNP. Rebase m_j=|a_j|+2 and get prefix windows, with c=1. For (2), if λ(a) polynomial in |a| then choose k larger than c times that exponent plus constants; on sufficiently large m the guaranteed failure length lies ≤m^k, contradiction. This is precisely the dual certificate version of earlier Z800 QBPoly/ C1121 Theorem2 windows from a fixed degree failure-size bound. It is a mathematical failure-size criterion, not a computable certificate of negative completeness failures. Unlike earlier quadratic SAT-search failure, an UNSAT input with no accepted cert is not itself FP witnessed by a satisfying assignment; do not simply reuse the positive search bound as if equivalent.

The prefix condition does not follow from NP⊆P/poly or coNP⊆NP/poly alone: those only provide possibly separate polynomial-size advice for each length. Concatenating all advice up to m^k requires growing polynomial exponent in m, and a parameter in a full principal polynomial cut must be bounded by one external exponent. Neither can one choose a single good length L and pack its circuit as advice while ignoring inputs of lengths polynomially larger than L generated in the model. Any claim of implication needs genuinely shared short advice or a uniform evaluator, not separate length-local circuits.

## 4. Novelty, plausibility and next direction

The full-cut equivalence is the coNP verifier analogue of C1121 robust polynomial decision model criterion and prior fixed-clock QBPoly work (Z800 cited in C1217–C1224 master claims index; actual archived source not present in this checkout), not wholesale novelty. The new finite-advice robust elimination is an elementary substantive refinement of standard robust simulation and Jerábek's finite-advice safety test. Search located no identical theorem, priority unverified. It gives a precise sufficient condition strictly *different* from simply assuming actual NP=coNP; logical strictness between the classes unproved. Primary sources: Krajíček–Pudlák CSL89 pp202–205 classical cofinal proof model and explicit warning standard-degree; Alam–Moniri 2022 p171 notes proof bounds beyond nonstandard threshold, their bounded model companion stronger; Oliveira 2025 Lemmas5.9–5.12 classical result, not external fixed-degree. See R1689/R1709 for exact references.

Fortnow's Dec. 2026 query-collapse result (C1121 reviewed author manuscript Thm18, [paper](https://github.com/fortnow/AI-Papers/blob/main/two-queries-collapse.pdf)) provides P^{NP[1]}=P^{NP[2]} plus NP≠coNP ⇒ SAT∈r.o.P; that stronger assumption yields the above model and original deterministic D model by C1121. Neither query collapse nor global constant-advice inclusion is a broadly believed premise; both collapse PH. Robust constant advice/robust NP alone avoids that known global implication but remains unproved and not a consensus. We have no derivation from bare P≠NP, PH noncollapse, OWF, or NP⊄P/poly. The latter furnish negative endpoint or obstruct full-cut windows under more uniform hardness; they do not supply positive standard-degree certificates.

A stronger future direction is a non-full model where internal UNSAT disagrees with ambient SAT, together with a single uniform relative checker whose certificates have fixed polynomial size in F and new parameter. ROOT1703 relative saturation provides arbitrary individual polynomial exponents but no uniform fixed exponent; A1713's reflection obstruction explains why replacing long relative certs by merely opaque sound succinct checking does not automatically repair it. No new degree variant is offered as a substitute.

No full native compiler or model theorem Lean-mechanized here; proof mathematical. No commit/push.
