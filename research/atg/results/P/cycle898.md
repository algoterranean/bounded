# P898 — Finite-prime resource envelope, exact profile closure, and the quantitative consequence of synergy

Loop82 publication research. Dependencies [G845](../G/cycle845.md), [G855](../G/cycle855.md), [G861](../G/cycle861.md), [P884](cycle884.md), [P891](cycle891.md), [Z297](../Z/cycle297.md). This report does not settle whether two distinct guarded modular axes generate a general interpreter grant beyond the baseline. It provides exact rules for the largest two modular axes in **any finite prime family**, a canonical closed-profile classification despite possible synergy, and a stronger quantitative necessary circuit consequence for positive general synergy. No manuscript/PDF modification, external submission, priority claim or assumed ACC lower bounds.

## 1. Finite-prime family and the two-highest resource envelope

Let p_1,...,p_n, n≥2, be separately fixed distinct standard primes. Let 0<s_i<1 and 0≤b≤min_i s_i be real open-cut parameters. Define the old-language theory

    D_P(s;b)=Th(V0
        + {H_{p_i,a}: i≤n, a∈Q, 0<a<s_i}
        + {B_d: d∈Q, 0<d<b}).

By P884's audited internal prime-power compiler, each p_i axis equally supplies all separately fixed powers p_i^e at the same indices; they do not change this theory. Let s_(1)≥s_(2)≥...≥s_(n) be sorted coordinates, counting multiplicity.

For each target prime p_i, choose an index j≠i with maximum s_j among the *other* primes. Put

    u_i = max(b, max_{k≠j} s_k).

Then for rational 0<a≤1,

    H_{p_i,a} provable in D_P(s;b) whenever a<s_i;
    H_{p_i,a} unprovable in D_P(s;b) whenever a≥u_i.

The latter includes equality at rational cut boundaries. For a prime ℓ not in P, the same argument gives no H_{ℓ,a} theorem with a≥s_(2) (choose j of largest s_j). The general spectrum satisfies

    {d:0<d<b} ⊆ {d∈Q∩(0,1]:D_P(s;b)⊢B_d}
              ⊆ {d:0<d<s_(2)}.

**Proof of upper bounds (actual finite support).** Suppose a finite proof of H_{p_i,a} uses finitely many original grants. Among all axes except j their indices are strictly below s_k≤u_i≤a, as are the used baseline indices. Choose a rational c<a above *all those finitely many indices*, even when a=u_i is a rational boundary. The one-characteristic theory J_{p_j,c}=M_{p_j}+B_c contains every selected axiom from the j-axis by full prefix reconstruction, and every selected other-prime/baseline axiom via Z297 same-scale compilation and monotonicity. But the characteristic-p_j hull omits H_{p_i,a} because c<a and p_i≠p_j. This contradicts the alleged proof. For absent ℓ use j the highest axis; all remaining scales are at most s_(2), and ℓ≠p_j. For B_d with d≥s_(2), likewise select j highest and c<d above finitely used other/baseline indices. J_{p_j,c} omits B_d because it would imply a higher-scale opposite-characteristic H by Z297. The lower containments are the actual axioms. No proof uses a hull with two unbounded distinct prime gate types.

For an axis that is first or second in the sorted order (including ties), u_i=s_i; for lower axes u_i=s_(2). Therefore:

- The **largest two individual axes are exact**, including open rational boundary, even in the presence of arbitrary additional finite lower-prime axes.
- Every lower axis may have unknown added spectrum only strictly below the second-highest cut and above its own stipulated cut.
- Every absent prime's possible spectrum and the general interpreter's possible spectrum are bounded above by the second-highest cut.
- For n=2 this recovers G855's exact two modular spectra and min(s,t) general bottleneck. It does not imply an exact ≥3-axis order.

This is a strict spectrum envelope, not just an inequality on supremum values. For fixed composite modulus m, P884's internal CRT equivalence means its spectrum is exactly the intersection of its prime-factor spectra. In particular, for a composite supported only on the two largest primes the exact spectrum is the smaller of those two cuts.

## 2. Exact top-two finite propositional/lattice structure survives additional lower axes

Fix any additional finite collection of primes, their cut values w_k and the general baseline b. Let p,q be two distinct variable primes with cuts s,t satisfying 0<s,t<1 and b, w_k≤min(s,t). Then at fixed background the two-dimensional resource order in (s,t) is exact (both top axes exact by §1).

More strongly, finite truth-pattern realization for selected H_{p,a},H_{q,a'} atoms still holds with precisely their compulsory open-cut truths and within-axis monotonicity rules. Let a,b' be smallest desired false index on the p/q axes respectively, when such exist. For any finite subset of base axioms plus finite desired literals, if both kinds are false choose rational c<a,d<b' covering the used and required true p and q indices. Choose both c,d above the finitely used lower-prime and baseline indices, and let e≤min(c,d) cover all those latter indices. These choices are possible because the background cuts are at most min(s,t), false indices are at least the corresponding cuts, and actual used indices are strictly below their endpoints. Use the G861 joint hull with ordinary gates, p-gates at c, q-gates at d, and arbitrary gates at e; B_e includes ALL selected lower-prime grants by same-scale compiler, even if there are many distinct lower characteristics. The two fields F_q and F_p see the nonmatching modular type at c or d, respectively, and arbitrary gates at e≤min(c,d). The group-translation finite-list omission argument gives one hull falsifying both targets. All higher desired false indices are then false. If only one axis has false atoms, use the full other characteristic J with its arbitrary scale below the false threshold, covering all finitely used lower-prime indices. If neither false, the standard model works. Compactness supplies a model of the full base and admissible finite pattern. This extends to separately fixed powers of the two primes by P884 and to their fixed composite atoms by CRT.

Consequently, the P884 actual finite-meet/Catalan theorem generalizes verbatim to any fixed background of finitely many lower-prime resources: choose n crossed (s_i,t_i) points above that background. Simultaneously falsify the finite list of missing p/q probe atoms in a target point exactly as before, so the finite actual logical closure is anti-isomorphic to the nonempty upper sets of the interval-containment poset and has C_{n+1}−1 elements. Its two measured top profiles preserve meet minima and join maxima, and there is still no claim about other profile values at the actual intersections.

If the fixed background cuts (including baseline) are left-c.e., the same disjunctive probes give c.e. axiomatizability of an irredundant finite meet iff every one of its finitely many top-two coordinates is left-c.e. Necessity uses the exact two-axis disjunctions; sufficiency enumerates all background/variable cut axioms then intersects finitely many c.e. theorem sets. No need to assume that the lower axes themselves have exact spectra. Without fixed effective background, we make no necessity theorem for their originally stipulated (as opposed to actual closed) cuts.

This is an exact, natural ≥3-prime theory result but with **two variable top axes**, not an unjustified independent n-dimensional embedding. The mathematical reason for the restriction is clear: the comparison field can exempt one large characteristic, not two. A third independently variable *smaller* axis confronts mixed-modulus circuits at the two larger scales.

## 3. Exact closed-profile classification, even if synergy exists

The absence of an exact formula for synergy does not prevent an exact abstract description of presentation redundancy. For the above family define actual resource profiles

    ρ_i(s;b) = sup({0} ∪ {a∈Q∩(0,1] : D_P(s;b)⊢H_{p_i,a}}),
    λ(s;b)   = sup({0} ∪ {d∈Q∩(0,1] : D_P(s;b)⊢B_d}).

All spectra are downward closed by actual monotone guards. Every rational strictly below a displayed supremum is available, irrespective of whether the rational supremum itself is a theorem. The native compiler implies λ≤ρ_i for every axis i. The original parameters are bounded above componentwise by these profiles. By §1, every ρ_i≤max_i s_i<1 and λ≤s_(2)<1, so the closed tuple is itself proper/admissible.

**Canonical profile theorem.**

    D_P(s;b) = D_P(ρ(s;b); λ(s;b)).

Proof: every original grant is an axiom of the larger-cut presentation; every added strictly lower-cut grant in that presentation is already a theorem of the original theory by the definition of supremum and monotonicity. This is equality of deductive closures, not just equality of profiles. If the original theory proves its rational profile boundary, the canonical strictly open presentation also proves that boundary by equality; nothing silently adds a boundary axiom.

Therefore writing C(s;b)=(ρ(s;b);λ(s;b)) gives an extensive, monotone, idempotent closure operator on the admissible proper coordinate domain. For arbitrary presentations of this same finite prime family,

    D_P(s;b) ⊆ D_P(s';b')  iff  (s;b) ≤ C(s';b')
                            iff  C(s;b) ≤ C(s';b').

The first equivalence follows because every strict source index is available in the target exactly when its endpoint is at most the target's corresponding supremum. The second follows by monotonicity and idempotence; equivalently theory inclusion implies profile inclusion. Theory equality is exactly equality of closed tuples. In contrast to the profile projection for arbitrary theories in P860, this is a full classification of presentation equality **within the resource-generated family**, because its axioms are precisely the measured resources. It does not give an algorithm or explicit values for the unknown closure coordinates.

The closure is Scott-continuous at directed suprema that remain proper: if z_j are directed tuples with proper supremum z, every finite subset of the open-cut axioms at z is already in some z_j (each index lies strictly below a supremum, then directedness combines the finitely many witnesses). Thus D_P(z)=⋃_j D_P(z_j) as deductively closed sets, and the actual resource profiles of the union are the coordinate suprema. Consequently C(sup_j z_j)=sup_j C(z_j). No bound on effective evaluation follows. A fixed positive claimed synergy has finite proof support: if D_P(s;b) proves B_d for rational d>b, then the proof already holds at strictly smaller rational modular cuts s_i' < s_i and, if b>0, a strictly smaller rational baseline b'<b that cover all used grants (maintain b'≤min s_i'); if b=0 keep that baseline.

Actual joins of the resource-generated theories are the theories at the raw coordinatewise maxima (union of axiom cuts); their *closed profiles* are C(max). Within the fixed-point order of C, coordinatewise minima of two closed admissible tuples are again closed by extensiveness/monotonicity, giving the relative meet in this family. However the full deductive intersection can strictly exceed that member, as in G861/P884: new disjunctions may not change any individual resource spectrum. A complete abstract order classification here is thus by closed resource tuples for the generated theories, not the entire deductive lattice of all their intersections.

**Effective axiomatizability via actual closed profiles.** D_P(s;b) is c.e. axiomatizable iff all ρ_i and λ are left-c.e. reals. If its theorem set is c.e., enumerate each strict lower rational cut by generating the fixed grant formulas and listing all smaller rational indices upon encountering a provable grant (add nonpositive rationals automatically). Conversely if all profiles are left-c.e., enumerate the corresponding canonical open-cut axiom sets and V0; the canonical profile theorem gives precisely the same theory. This works even when the originally displayed lower-prime or baseline parameters are not left-c.e. No finite presentation conclusion follows just from this effectivity.

For **two primes** the known exactness collapses C to (s,t,γ(s,t;b)) where γ is the general resource supremum, b≤γ≤min(s,t). Thus varying baseline inclusion is exactly

    D_{p,q}(s,t;b) ⊆ D_{p,q}(s',t';b')
       iff s≤s', t≤t', b≤γ(s',t';b'),

or equivalently γ(source)≤γ(target) along with the two modular inequalities. The function γ(s,t;·) is extensive, monotone, idempotent and preserves proper directed suprema, and D(s,t;b)=D(s,t;γ). Effective axiomatizability is exactly left-c.e. of s,t,γ rather than necessarily the original redundant b. This is a sharp characterization of where the missing general-synergy theorem sits, rather than asserting that γ=b. At fixed effective baseline and fixed two primes it specializes to G855.

## 4. Quantitative necessary circuit consequence of a true general synergy

The existing G855 zero-baseline consequence used full mixed-prime modular gates and padded B evaluation. The following strengthens it to finite prime sets and positive baselines, with explicit conventional circuit size after eliminating the arbitrary local gates.

Suppose D_P(s;b) proves B_d for a fixed positive rational d≥b. This includes a rational baseline boundary, which is not itself among the strict-cut axioms: finite support still places the actual used general indices strictly below d. The proof uses finitely many guarded modular axioms and finitely many general indices strictly below b. Choose c with 0<c<b above the used general indices if any and b>0; if no general grants are used, put c=0. In either case c<d. Consider a named hull admitting ordinary gates, *all the fixed full MOD_{p_i} types* (only finitely many primes) and arbitrary gates of c-scale fan-in exp(O((log u)^c)) (bounded fan-in if c=0). It supplies the full prime-power arrays by G837/P884, hence every selected modular axiom, and supplies B_c and its smaller general grants by the actual guarded prefix functions (or no general grant is needed at c=0). This hull satisfies the finite premises of the proof, so finite-term extraction yields an actual B_d history witness in the same external circuit class. The witness depth and size bounds are fixed by the proof and selected finite cover; no oracle for solver correctness is used.

For any fixed P language on n-bit strings, unroll a deterministic polynomial-time algorithm into a polynomial-size layered monotone dual-rail circuit and encode its actual native interpreter command stream. The number of command blocks is polynomial in n (degree depends on the language). For host

    x = ceil exp(C (log(n+2))^(1/d))

with sufficiently large constant C, the requested block count fits G_d; the complete padded word is a constant-depth polynomial-in-x map of the n input bits, using fixed wiring/initial literals. Extract the actual output bit at the known checkpoint from the witness. Thus the selected class computes that P language by fixed-depth polynomial-in-x circuits with the full finitely many modular types and arbitrary gates of fan-in at most

    K = exp(O((log n)^(c/d))),

bounded if c=0. All size/output/verification operations remain polynomial in x. Each such arbitrary K-input gate can be replaced exactly by its truth-table DNF (at most 2^K conjunctions of K literals and one OR), adding a fixed depth factor and size at most O(K2^K). This is allowed nonuniformly even if the gate truth tables have no effective descriptions; it pays their full size. Each modular p_i gate reduces to a MOD_m gate for m=∏_i p_i by repeating every input m/p_i times (and adding a fixed number of constant bits for shifted residue tests). The total ordinary fixed-modulus ACC circuit size becomes

    2^{ O((log n)^(1/d)) + exp(O((log n)^(c/d))) }.

- If c=0 (in particular b=0), the result is a quasipolynomial-size fixed-modulus, fixed-depth ACC upper bound for every P language, as already observed for two primes.
- If 0<c<d, the displayed size is 2^{n^{o(1)}}. The exponent c/d is strictly below 1 because the proof uses only indices strictly below the claimed interpreter scale (even at a rational baseline boundary). The modulus is fixed for the finite prime set; depth can be chosen fixed from the B_d witness construction with constant extra decoder/mapping layers, and size constants may depend on the original P language. Nonuniformity is essential and no internal compiler converse is asserted.

The same conditional argument for a genuinely new prime H_{ℓ,a} above baseline yields such fixed-modulus ACC circuits for the *specific* MOD_ℓ predicate, using the corresponding padded residue scan rather than a general interpreter. It is not presently a contradiction for mixed moduli.

**Primary lower-bound calibration.** Williams [Non-Uniform ACC Circuit Lower Bounds](https://people.csail.mit.edu/rrw/acc-lbs-journal-final.pdf), Thms. 1.1–1.2, proves NEXP/poly-size ACC separation and strong fixed-depth subexponential lower bounds for E^NP, not for every P language. Murray–Williams [Circuit Lower Bounds for Nondeterministic Quasi-Polytime](https://people.csail.mit.edu/rrw/easy-witness-nqp.pdf), Theorem 1.3 (STOC 2018), fixes circuit size exponent k, depth and modulus first, then gives some language in NTIME[n^{log^e n}] failing those circuits, with e dependent on parameters. It does not state that one NQP language fails every possible quasipolynomial exponent. In particular do not infer a contradiction from the B_d/P upper bound plus P=NP by padding that NQP language: the padding can increase the quasipolynomial exponent depending on its time exponent. Known mixed-ACC results do not settle the needed P lower bound at these sizes. Accordingly the actual general-synergy question remains open; a sufficiently hard new P circuit lower bound would exclude it by contraposition, but we do not assume one.

## 5. Scope and publication value

The exact top-two survival theorem and closed-profile operator sharpen the structural paper without adding arbitrary syntactic axes. CRT/P884 already identifies the native composite modular resources; the genuinely open part remains where several high modular characteristics could combine to generate larger **general** trace budgets, or a smaller/new prime budget. The new fixed-characteristic envelope identifies precisely why two variable axes can be cleanly separated even in a richer finite background, while a third smaller axis is not resolved. The closed-profile theorem characterizes the exact equivalence/inclusion of the resource-generated axiomatizations accounting for potential redundancy, without computing the unknown synergy. Its effectivity statement concerns the actual cut endpoints, not input axiom-text length.

The elementary compactness/closure lattice facts are not claimed as generic novelty. Our contribution is their exact application to concrete native guarded grants and the quantitative two-highest upper boundary, plus the audited standard circuit consequence if general synergy holds. No all-prime independent order, no ACC lower bound beyond known results, no solution of conventional negative P≠NP nonproof or endpoint arithmetic independence.
