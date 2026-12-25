# P905 — Compact Pareto families, exact infinite resource intersections, and the effectivity of their individual-profile fibers

Loop83 publication research. Dependencies [G853](../G/cycle853.md), [G861](../G/cycle861.md), [P884](cycle884.md), [P891](cycle891.md), [P898](cycle898.md). This is an infinitary extension of the finite logical Catalan lattice, not an extension of bounded-arithmetic independence to TV0 or PV1. It uses the actual native two-resource joint omissions already proved, and neither assumes nor solves mixed-prime general-interpreter synergy. No manuscript/PDF changed or publicly submitted.

## 1. Compact families of points: exact common-axiom presentation

Write T(s,t) for either K_p(s,t) with native resource atoms X_a=H_{p,a}, Y_b=B_b, or the two variable top-prime axes of P898 with fixed lower-axis/general background and atoms X_a=H_{p,a}, Y_b=H_{q,b}. In the first case let Q be a nonempty compact real rectangle contained entirely in 0<t≤s<1; in the second let it lie entirely in the proper region above the fixed background. In both cases Q has a greatest point. All axes are strict rational lower cuts. The common old-language base T_* is V0 in K, and V0 plus the fixed background in D. For proper u=(s,t) in Q:
- T(u)=Th(T_*+{X_a:a<s}+{Y_b:b<t}), 0<a,b≤1 rational.
- Every X_a (respectively Y_b) is individually provable iff a<s (respectively b<t), including omission at rational equality.
- A finite nonempty native positive clause χ=∨_i X_{a_i} ∨_j Y_{b_j} belongs to T(u) iff at least one listed strict inequality holds. This is the joint omission theorem, not a consequence merely of individual omissions: see G861 §§4,6 and P898 §2.
- T(u)⊆T(v) iff u≤v coordinatewise; actual T(u)∨T(v)=T(max(u,v)).

For any nonempty subset A of Q put F(A)=⋂_{u∈A}T(u) (literal intersection of deductively closed old-language theories). The new result holds whenever A is Euclidean compact, in particular for a continuum of Pareto points. Write C(A) for the set of finite nonempty native positive clauses χ satisfying

    ∀(s,t)∈A [(∃ X_a in χ: a<s) or (∃ Y_b in χ: b<t)].

**Theorem 1.** For every nonempty compact A⊆Q,

    F(A)=Th(T_*+C(A)).

Proof: every clause of C(A) is a theorem at each point, hence belongs to F(A). Conversely take any old-language φ in F(A). For each u∈A, a finite proof of φ at u uses finitely many cut axioms and finitely many background axioms. Collect the cut axioms as the finite conjunction θ_u (possibly empty); the deduction theorem gives T_*⊢θ_u→φ. The set of parameter points where all conjuncts of θ_u are individual axioms is a relative Euclidean open upper rectangle (since all threshold inequalities are strict, and the empty conjunction works at all points). These sets cover A. Compactness of the actual parameter family gives finitely many u_1,...,u_m covering A. Then T_*⊢(∨_{j≤m}θ_{u_j})→φ, and this disjunction of finite conjunctions has finite conjunctive normal form of native positive clauses. Every such clause has at least one individual atom true at each u∈A because some entire θ_{u_j} is true there. Therefore the CNF clauses belong to C(A), giving φ in Th(T_*+C(A)). If an empty conjunction occurs, φ is already in T_*. No infinitary object-language connective, no effective proof bound, and no external circuit evaluator beyond G861 are used.

The proof uses compactness in the ordinary *parameter* topology, quite separately from the G861 first-order model compactness used to establish the pointwise resource nonproof. It does not replace G861: exact determination of C(A) from inequalities rests on simultaneous actual native omissions.

## 2. Order classification of all nonempty compact families

For A⊆Q write U(A)=↑_Q A={v∈Q:∃u∈A, u≤v}. If A is compact then U(A) is compact: it is the projection to Q of the closed order relation restricted to compact A×Q.

**Theorem 2.** For a nonempty compact A and any nonempty B⊆Q,

    F(A)⊆F(B) iff ∀v∈B ∃u∈A (u≤v)
              iff U(B)⊆U(A).

Sufficiency is monotonicity at each such u≤v. Necessity: if no u∈A lies below some v∈B, each u exceeds v on at least one coordinate. Choose a rational threshold strictly between that coordinate of v and u; the corresponding atom is individually provable at u, absent at v. Its strict-truth region is relatively open. These regions (one per u) cover A and have a finite subcover. Disjoin the finitely many selected atoms. The disjunction is in F(A), but by G861 exact native clause omission is not in T(v). Thus it is not in F(B). In particular F(A)=F(B) for compact A,B iff U(A)=U(B). This is full actual theorem-set inclusion/equality, not merely profile inclusion.

Hence A↦F(A) factors through a bijection between nonempty compact upper sets U of Q, ordered by **reverse inclusion**, and the corresponding actual resource-intersection theories ordered by inclusion. Every compact upper U appears by taking A=U. This is an exact continuum extension of P884's finite nonempty-upset order, with ordinary topology explicitly controlling the allowable intersections.

## 3. Actual logical lattice operations; arbitrary joins

For nonempty compact A,B⊆Q define max(A×B)={max(u,v):u∈A,v∈B}, a nonempty compact set by continuity. Then

    F(A) ∩ F(B) = F(A∪B),
    F(A) ∨ F(B) = F(max(A×B)),
    U(max(A×B)) = U(A)∩U(B).

The meet identity is literal. The inclusion from the left in the join identity follows from T(u)∨T(v)=T(max(u,v)). For the reverse, Theorem 1 says it suffices to prove every χ common to all max(u,v). For each native atom, its strict truth at max(u,v) is equivalent to truth at u or at v; hence the same holds for a finite positive clause. If χ fails at some u∈A, it must hold at every v∈B. Otherwise it holds on all A. Thus χ belongs to at least one constituent F(A),F(B), and the actual join proves it. This simple clause argument avoids extrapolating finite distributivity to arbitrary operations of the full deductive lattice.

The resulting subfamily is also closed under **arbitrary nonempty actual joins**, not merely finite joins. Let {U_i:i∈I} be nonempty compact upper sets of Q. Their intersection U is nonempty (all contain Q's greatest point), compact, upper. Monotonicity gives ∨_i F(U_i)⊆F(U). For the reverse, for any χ∈C(U), its failure region in Q is a closed lower rectangle (possibly all of one axis, or empty if a redundant always-true atom occurs). Since it misses ⋂_i U_i, compactness of Q yields a finite subfamily whose intersection already misses that failure region. By the finite join theorem, that finite subjoin proves χ. If the finite subfamily is empty, the clause holds on all Q and in every F(U_i); I is nonempty. Theorem 1 proves the reverse. This is an actual arbitrary-join identity in the full deductive-theory lattice, as a consequence of native clause compactness.

For arbitrary nonempty meets there is a distinction. The meet **within the compact-upper-set subfamily** maps to closure_Q(⋃_i U_i), which is compact upper (coordinatewise join with a fixed v preserves limits and witnesses upward closure). It is the largest theory in this subfamily below them all by Theorem 2. But the actual external intersection may be larger. For rational s in the interior of Q's first-coordinate range and fixed t, choose s_n↓s with s_n>s. Every T(s_n,t) proves X_s and their actual intersection does too. The closed union of their principal upsets is exactly ↑_Q(s,t), whose F-value T(s,t) omits X_s. Thus the relative arbitrary meet is genuinely weaker. Nor can the actual intersection be *some other* member of the compact subfamily (the relative greatest lower bound argument). This counterexample explicitly uses an open rational cut boundary. The report does not assert a similar failure at every irrational boundary, or classify all noncompact intersections.

## 4. Exact effectivity on a fixed computably compact rectangle and Pareto line

Now assume Q has fixed rational endpoints, still entirely proper, and T_* is c.e. axiomatizable (automatic for K; in the P898 D case assume the fixed background has left-c.e. cut coordinates). Say a closed U⊆Q is effectively closed, or co-c.e. closed, if its relative complement is an effectively enumerable union of rational open rectangles. (This is negative-information representation, not decidability of membership or a positive dense sequence.)

**Theorem 3.** For every nonempty compact upper U⊆Q,

    F(U) is c.e. axiomatizable iff U is effectively closed.

Sufficiency: enumerate every finite positive native clause. Its strict truth region is a finite union of rational relative open halfplanes, with empty truth region permitted. To recognize that this region covers U, enumerate the open complement of U and look for a finite cover of the whole rational rectangle Q using the enumerated complement and the clause region. Coverage by finitely many rational open rectangles (halfplanes intersected with Q likewise) is decidable by the finite rational endpoint/cell decomposition with boundary cells; relative inequalities are included exactly. Compactness gives finite coverage iff the clause holds on U. Dovetail, yielding c.e. C(U), then Theorem 1 and c.e. T_* give c.e. axioms.

Necessity: from c.e. axiomatizability enumerate the actual theorem set. For every rational a,b∈(0,1], the clause X_a∨Y_b belongs to F(U) exactly when U misses the closed southwest box {s≤a,t≤b} in Q. Dovetail checking these explicitly computable formulas against the theorem enumeration. Output the relative open southwest region {s<a,t<b} whenever the clause is found. The union avoids U. Conversely for v∈Q\U, closedness and upwardness of U imply that one can choose rational a>v_s,b>v_t sufficiently close so the closed southwest box misses U. Indeed if every such box met U, take a sequence u_n∈U with u_n≤(a_n,b_n)→v. A convergent subsequence gives u∈U with u≤v; upwardness gives v∈U, contradiction. Q proper ensures v's coordinates are below 1, so the strict rational choices exist even at the upper relative boundary of Q. Therefore v is covered by an output region. This is an effective enumeration of Q\U; no oracle for theorem nonmembership or for real point equality is used.

For arbitrary nonempty compact A⊆Q, Theorem 3 characterizes F(A) by effectivity of U(A), not necessarily that of the raw set A (dominated points are invisible). If A lies on a fixed rational nondegenerate Pareto line segment L={(s,c−s):l≤s≤h}⊆Q, with rational c,l,h, every two distinct points on L are incomparable. Consequently U(A)∩L=A. In that case we have the stronger exact equivalence:

    F(A) c.e. axiomatizable iff A effectively closed in L.

Necessity by intersecting the effective open-complement enumeration with the fixed computable parametrization of L. Sufficiency can either show U(A) effectively closed or directly semidecide coverage of A by each positive clause: each clause region restricted to L is a finite union of rational relative open intervals; enumerate the complement of A along L and test finite coverage of [l,h]. Then Theorem 1. This is not the same as requiring each point of A to be computable. Finite crossed families recover the effectivity probes of P884 through effective negative information. For K along s+t=1, a singleton on the line is effectively closed iff its coordinate is computable, consistent with its two open cuts both being left-c.e.

## 5. Exact continuum fibers with the same resource profile

Take e.g. the fixed proper line L={(s,1−s):0.70≤s≤0.75}, inside Q=[0.70,0.75]×[0.25,0.30]. For any nonempty compact A⊆L containing both endpoints, the individual strict-cut profiles of F(A) are exactly (0.70,0.25): an individual atom is a theorem iff its threshold is strictly below the corresponding minimum. Equality at the rational minima is omitted by the constituent at that endpoint. But Theorem 2 on an antichain gives

    F(A)⊆F(B) iff B⊆A

for any compact A,B⊆L. In particular there are continuum many distinct actual theories in this one fixed individual-profile fiber: already A consisting of the two fixed endpoints plus one varying interior point gives continuum many pairwise incomparable theories, and all nonempty compact endpoint-containing subsets are represented. A stronger order embedding of the full power set of the natural numbers arises by fixing a convergent sequence of distinct interior points plus its limit and both endpoints, then choosing any subset of the sequence (each such set is compact). This does NOT identify arbitrary effective presentations: there are only countably many c.e. theories, and Theorem 3 gives the exact effectiveness condition for this fiber. These theories preserve the prior scoped nonproofs by being subtheories of proper constituents; no claim of negative conventional independence or TV0/PV1 endpoint transfer.

All these compact-intersection theories (indeed every F(A) for nonempty compact A⊆Q) are **not finitely axiomatizable in the old language**, as extensions of V0. Suppose a finite list Γ generates F(A) over V0, and select u∈A minimizing its first coordinate s_min>0 (by compactness). Every γ∈Γ has a finite proof in T(u); combine these finitely used axioms. For K all selected modular and general thresholds are strictly below s_min because t_u≤s_min; choose c<s_min above them, and T_c contains the finite support. For mixed D use J_{q,c} with the full other prime q and c<s_min above all finitely used p-axis, baseline and lower-prime thresholds (the fixed background lies below both variable axes; strict cuts ensure the finite indices are smaller). This comparison theory therefore proves Γ, yet omits X_a at any rational c<a<s_min by the appropriate G845/G847 opposite-prime or pure-scale argument. But X_a is common to all A by minimality of s_min, contradiction. This is finite axiomatizability over V0, not necessarily over an arbitrarily enriched infinite fixed background.

Unlike cardinality alone, which can be obtained from generic order-theoretic constructions (P860), this family has a fixed native computational bit-scale profile, exact common-clause presentation, and an exact effectivity criterion. The information absent from raw profiles is the geometry of *alternative* trace guarantees: e.g. X_a∨Y_b tests whether A misses a particular southwest rectangle even when neither resource alone is common.

## 6. Appendix: all finite Catalan profile fibers and an exact counting algorithm

This records the earlier P898 supplementary observation. In P884 take n crossed points, s_1<...<s_n and t_1>...>t_n. Every meet in the finite actual lattice is represented uniquely by a nonempty antichain of intervals [l,r] with both endpoint sequences strictly increasing, l_i≤r_i. Its individual profile is (s_i,t_j) where i=min r and j=max l.

Every one of the n² formal pairs occurs: for i≥j choose the singleton interval [j,i]; for i<j choose the antichain {[i,i],[j,j]}. Hence there are exactly n² distinct profiles among C_{n+1}−1 distinct theories.

For i≥j, all endpoint feasibility inequalities are automatic (all left endpoints≤j≤i≤all right endpoints). With k intervals, fix max left j and min right i, then choose the other k−1 left endpoints among j−1 and remaining right endpoints among n−i. Thus the fiber size is

    f_n(i,j)=Σ_{k≥1} binom(j−1,k−1) binom(n−i,k−1)
            =binom(n−i+j−1,j−1).

For arbitrary i,j, count by prefix DP scanning u=1,...,n. Select a left membership L_u∈{0,1}, allowed only for u≤j and forced 1 at j. Select right membership R_u∈{0,1}, allowed only for u≥i and forced 1 at i. Maintain d=Σ_{v≤u}(L_v−R_v)≥0; from each state sum the at most four allowed choices with new d≥0. Start d=0 and finish d=0 after n indices. The output counts exactly feasible distinct antichains (prefix balance iff sorted l_k≤r_k), with O(n²) additions per prescribed profile. No empty antichain because endpoints i,j forced.

For the extreme common profile (s_1,t_n), min right 1 forces [1,1] and max left n forces [n,n]; for n≥2 every other antichain interval lies in [2,n−1]. Any antichain there, including empty, is admissible. The fiber has exactly Catalan C_{n−1} theories. For n=1 the same numerical formula C_0=1. Thus even this single fixed profile has exponential degeneracy with n chosen Pareto generators. The continuum compact construction in §5 gives an infinitary counterpart, with no counting of arbitrary mathematical statements or claim about absolute axiom-text description length.

**Finite diagnostic PASS.** Direct enumeration of all endpoint-subset pairs for n=1,...,10 checked all 385 distinct profile fibers against the DP, the i≥j closed formula, the extreme Catalan count, and the total C_{n+1}−1. This is a finite control, not a substitute for the symbolic count.

## 7. Primary comparison and novelty limits

The compact-upper-set poset with reverse inclusion is the familiar Smyth/upper powerdomain construction in topology and domain theory, not a novel abstract lattice. Primary example: X. Xu, X. Wen, X. Xi, [On Scott power spaces](https://arxiv.org/abs/2207.08720) (2022), study nonempty compact saturated sets endowed with the Smyth order. P905 does not need their topology coincidence or general well-filteredness theorems: it proves the required representation directly on an ordinary compact coordinate rectangle. In particular it makes no assertion that Euclidean-compact upper sets exhaust compact saturated sets in every domain. P884's finite Catalan count and its present fiber counts are likewise elementary combinatorics conditioned on native logical separation.

The publication contribution under study is an **exact realization** of this concrete compact logical order by original-language guarded bounded-arithmetic resource theories, using G861's verified actual computation and distinct-characteristic simultaneous omission; plus a complete finite-positive-clause presentation, actual arbitrary-join identity, and effective-closed-set correspondence at a fixed effective native background. Neither general topology nor standard computability representation facts are claimed as new. This supports a substantive structural extension of Rev891, but needs independent proof review and closer bounded-arithmetic literature comparison before claiming novelty. It leaves mixed-characteristic synergy below the second-largest scale and the main conventional negative nonproof endpoint gap unresolved.
