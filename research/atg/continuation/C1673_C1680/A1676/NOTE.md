# A1676 — Full-cut decision models with a simultaneous omitted proof anchor: exact compatibility criterion and sparse-degree rebasing

We investigate ROOT1671's actual full bounded cuts and L1614's ordinary protected hull. We do not assume that internal SAT decision provides EF soundness/completeness. The new result is that R1458's exact full-cut premise already suffices to construct a model of literal D with a genuinely omitted resolution certificate, indeed with a common omitted anchor for any fixed list having an appropriate dense subexponential proof-size gap. An exact joint criterion identifies what is missing for the EF/NP≠coNP version. This does not infer the R1458 premise from a mainstream hardness assumption.

## A1676.1 Exact full-cut simultaneous compatibility

Use R1458's existing standard semantic functions Good(e,d,r) and H_e(r)=(r+|e|+t_e(r)+2)^C, with fixed C≥2. Good means honest first terminal and correct standard SAT verdict on every legal raw input through r, within its actual individual input length clock. t_e is maximal elapsed through that radius. Good implies H_e(r) is defined, monotone on its defined initial segment, H_e(r)≥r², and for r≥max(m,2), |e|,d≤m,

  H_e(r)+2 ≤ (r+2)^(D m)

for fixed standard D, as in R1458. Use the same verified physical record length/ordinary raw/native interfaces of R1458. Fix standard sound FP refutation checkers R_1,R_2,…, not necessarily complete, and the exact FP bank checker of A1669. Define joint finite condition JFC for every fixed k and bound M:

  there are legal standard e and unary degree magnitude d>0, m≥M,
  |e|,d≤m, and standard genuine UNSAT A with genuine exact bank B,
  |A|,|B|≤m,
  Good(e,d,H_e^k(m)),
  and no R_j(A,π) for j≤k, |π|≤H_e^k(m).

Defined H-iterates through k are part of this condition; they can be expressed by finite ambient arithmetic formulas, not assumed FP-decidable.

**Theorem:** Under standard P≠NP, JFC holds iff some full initial length-cut model I of a standard elementary ultrapower, closed under fixed FP length bounds, satisfies literal D and has a common internally UNSAT exact-bank anchor A,B with no represented certificate for every fixed R_j. I then models U_b and ordinary T₂, by bounded absoluteness. If the R_j are complete, this witnesses D ∧ ⋀_j ¬CompBank_Rj in the model (the conjunction is external).

Sufficiency: choose each i-th sample realizing k=i,M=i. In the same ultrapower take the length cut union of [0,H_e^j(m)] over external j. Good, physical totality, correct ambient truth and actual assignment/record closure are exactly the R1458 argument; data lengths and code/degree are bounded by m. Genuine exact bank and UNSAT transfer to the ambient model. Every represented certificate length lies below some orbit iterate j; for sample indices i≥max(j, checker index), the i-th exclusion rules it out. Thus no represented certificate and no represented assignment of this one anchor.

Necessity: any such full cut satisfying D has a code/degree witness. Choose infinite length m in its cut dominating code/degree and both anchor data lengths. Because all ambient words of represented lengths are present, actual SAT truth is absolute: if A were ambient SAT, a genuine assignment of polynomial length in |A| would be in the cut. Hence A genuinely ambient UNSAT. Genuine record correctness implies Good at all represented radii; the maximum actual run through a represented radius is attained on a represented word and its honest record is represented, so H_e maps represented radii back into the cut (R1458 necessity). By fullness no R_j certificate of length below any represented radius exists even in ambient model. Apply elementarity to the finite conjunction for each standard k,M. This proves JFC without inferring an effective joint-hard sequence or any uniform proof-system soundness predicate.

JFC includes the finite correlation between easy SAT windows and a hard negative proof anchor. NP≠coNP alone supplies arbitrarily large inputs defeating any fixed polynomial certificate bound (ROOT1671); FC alone supplies arbitrary finite correct H-orbits (R1458). Combining these independent existential choices is not valid and polynomial proof hardness also does not dominate a growing-degree H-orbit.

## A1676.2 A nontrivial conditional compatibility theorem using middle-orbit rebasing

Assume FC, R1458's fixed-depth finite condition with no anchor. For each i choose m_i≥i+2, e_i,d_i≤m_i (code size and literal degree magnitude), and Good through H_{e_i}^{2i}(m_i). Set

  n_i = H_{e_i}^{i}(m_i),   r_{i,j}=H_{e_i}^j(n_i)  (j≤i).

Then n_i≥m_i^(2^i); m_i≤n_i^(1/2^i). For each fixed j, all sufficiently large i have r_{i,j} defined, and

  log₂(r_{i,j}+2) ≤ (D m_i)^j log₂(n_i+2).

Thus log₂(r_{i,j}+2) = n_i^{o(1)} as i→∞, for every fixed j. Explicitly for every fixed ε>0, j, eventually (D m_i)^j ≤ n_i^(ε/2), and log₂(n_i+2) ≤ n_i^(ε/2); tightening the exponents gives a strict o(n_i^ε) bound. Each fixed j post-rebase radius is smaller than 2^(n_i^ε) eventually for every ε>0. Yet r_{i,j}≥n_i^(2^j), so all fixed polynomial powers of n are represented.

Construct I as in R1458, now with n=[n_i] and post-rebase orbit. This is a D+U_b (thus T₂) model. It contains all ambient words of each fixed polynomial length in n, but for every standard ε>0 its represented word lengths are individually eventually below 2^(n_i^ε) along the standard samples (the inequality refers to ambient arithmetic, not a real-power primitive). The cut is proper because r_{i,i} eventually exceeds every fixed r_{i,j}; physical closure and correct verdicts unchanged by rebasing. We did NOT assume a polynomial bound for the elapsed-time growth in n with standard exponent; the rebasing absorbs growing d into a subpower factor in the logarithmic upper bound only.

Let a fixed standard family of genuinely UNSAT raw G(t) exist at all sufficiently large integer parameters t, with actual word size ≤t^b and a banked instance A(t)=H(G(t)), B(t) of total length ≤t^B, where b,B fixed. Suppose for each chosen fixed refutation checker R_j (or any fixed finite list), every refutation of A(t) has length ≥2^(t^δ_j) for some fixed δ_j>0, eventually in t. The exponent and threshold may depend on the checker. No uniform algorithm choosing refutations is assumed, and the family need not be computable for the model argument. Choose A_i=A(n_i), B_i=B(n_i). Polynomial closure puts these words in I. The logarithmic radius bound implies every represented certificate length is strictly below each checker's lower bound eventually. The same exact genuine anchor has no represented witness nor any of the chosen certificates. Multiple fixed families at those scales also yield simultaneous distinct omitted anchors.

**Concrete unconditional proof-hardness instantiation:** choose standard pigeonhole CNFs with parameter t. Their explicit unary-index raw encoding is polynomial in t, and Haken's exponential Resolution lower bound (The Intractability of Resolution, TCS 39 (1985), DOI 10.1016/0304-3975(85)90144-6) gives at least 2^(t^δ) checked resolution proof length for some δ>0 after recoding/weakening, for all large t. A1669.2's polynomial selector-zero proof restriction H(G)→G transfers the bound to actual exact-bank formulas, possibly with smaller δ. Therefore FC permits a single full initial cut I ⊨ D + U_b + ¬CompBank_Res with genuine minimally UNSAT banked PHP anchor. The proof-hardness input is unconditional; existence of the D-model still depends entirely on FC and the verified native interfaces. The result excludes using resolution-completeness obstruction alone to rule out the full-cut D route. It supplies no ordinary-PV proof of ¬D or of its negation.

For EF this argument would require an independently established dense subexponential proof-length lower bound (or exact JFC, which is weaker/different). NP≠coNP, PH noncollapse, and P≠NP do not establish that bound in this argument. In particular no inference from arbitrary hard sparse scales to the chosen middle-orbit scales is made. An additional premise of a.e. strong CIRCUIT SAT hardness instead obstructs FC by R1458; proof-length hardness is not circuit hardness. No claim the combination for EF is known consistent. The construction is useful chiefly because it gives a precise simultaneous compatibility result for the ACTUAL native D full-cut route, rather than requiring a generic table.

## A1676.3 Ordinary protected cofinal model: exact extension incompatibility, not D contradiction

Let K be L1614/R1612's ordinary PV protected cofinal model with genuine exact bank A,B, no represented assignment of A and no represented EF refutation. Assume hypothetically K⊨D witnessed by e,u. Apply D to A with any actual represented challenge. Since no represented A assignment exists, the genuine Q reply must be NO and have physical record W. For the original deterministic native checker, all valid first-terminal records of this same code, clock parameters and raw key have the same verdict (ordinary verified uniqueness interface). The record W and its valid NO verdict are signed open facts.

By the KP extension theorem invoked in L1614, K has an ordinary extension K⁺ preserving these signed facts and containing a genuine A assignment a. K⁺ cannot satisfy D with the *same* e,u: query (A,a). Any represented physically valid response has the old NO verdict by uniqueness, and violates the NO clause because Val(A,a). YES cannot have a genuine same-code different-verdict first-terminal record. This directly addresses the actual record semantics, not abstract Boolean classification. The same reasoning applies to **any** protected ordinary extension witnessing one old negative key with an old genuine NO record of that solver. It requires only preservation of raw key, code, clock, physical-record checking and valid witness facts.

Importantly, K⁺ need not model D at all, and might model D with another code/degree. L1614/KP does not say every such ordinary extension preserves a universal-existential totality sentence with its old witnessing parameters. D includes an unbounded existential output/record and a universal challenge, not a signed atomic diagram fact. Consequently the extension argument cannot contradict K⊨D. Nor does the complete full cut of §2 admit an elementary extension witnessing its ambient genuinely UNSAT anchor; elementary extensions preserve its negative existential assignment statement. The ordinary non-elementary KP extension and full true-bounded cut have fundamentally different extension guarantees. In particular absence of a *resolution* refutation never suffices for the EF extension theorem.

The actual proof target ¬D⇒CompBank_EF (or a protected D-model from P≠NP alone) remains open. A1669 calibration shows that certificate completeness in U_FP would require both P=NP and EF polynomially bounded in the standard theory; ROOT1671 gives a stronger-than-PV model without certificates from NP≠coNP. Neither theorem supplies native totality. A finite repair argument that chooses positive witnesses after freezing a code must account for the signed old NO record incompatibility above, rather than relying on arbitrary extension or saturation.

Verification scope: supporting arithmetic controls and small Lean lemmas check rebasing exponent algebra/old-NO incompatibility, not FC, Haken, model theory or the full native compiler. No commit/push.
