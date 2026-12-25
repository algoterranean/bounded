# E517 — Feasible EF proofs for consecutive-point exact multiset fingerprints

Loop 35. Dependencies PI208 consecutive evaluation points, E509 bounded coefficient/root-evaluation proof and literal product transport, E493 actual sorting/refutation transport, E485 original direct-term extraction, PI203/L468 ground packages. The original native W, legal marked code, all physical rows and fixed quadratic Q are unchanged. We show polynomial literal EF refutation transport in both directions for the several-smaller-product certificate, replacing E509's huge power-of-two base. The new proof uses only unsigned finite-difference recurrences and positive integer cancellation, not a presumed feasible polynomial factorization or arbitrary Vandermonde inversion theorem.

## 1. Concrete fingerprint and exact arithmetic width

In each separate actual function/relation list of m>=1 distinct record occurrences, let X=(x_1,...,x_m) be the complete r-bit input record codes. A code injectively concatenates actual argument-color labels, payload, and actual unique occurrence ID, as PI207/E509. Guess m same-width output records Y, require adjacent order by (base key,ID), and adjacent same-real-base-key payload agreement. Actual ground formula roots and all color/range/Boolean gates are the original L492 conventions. Nullary keys use the empty key; m=1 is included, empty list imposes nothing.

Let R=2^r and T_j=R+j for j=0,...,m−1. Require the m literal bounded exact integer equalities

    A_X(T_j)=A_Y(T_j),
    A_V(t)=product_{i=1}^m (t-v_i) for t>=all v_i.

Every factor in every tested product is positive because v_i<R<=T_j. For s=r+ceil(log₂(m+2))+2, every T_j and every factor is <2^s. Thus exact multiplication through width ms+1 bits is sufficient for every tested product. Each product chain has the literal standard verified bounded subtraction/multiplication circuits and equality check. This is the consecutive-point CNF MultiProd_K(G), not the earlier single base B=2^(m(r+1)+2) circuit. Array lengths and public points are explicitly constructed from charged input records; no succinct variable exponent assumed.

The proof-only polynomial coefficient and difference arrays below may be larger than the tested product wires. Their widths are polynomial in m+r; this is **proof overhead**, not a claim that the actual input fingerprint uses those additional arrays.

## 2. From product equalities to equal nonnegative polynomial evaluations

Use E509's elementary symmetric recurrence for each record list V:

    e_(0,0)=1, e_(0,j>0)=0,
    e_(h+1,j)=e_(h,j)+v_(h+1)e_(h,j−1),

with out-of-range entries zero. All resulting e_j=e_(m,j) <=2^{m(r+1)} by the explicit prefix bound. Define the even/odd coefficient sums

    P_V(t)=sum_{j even} e_j(V)t^(m−j),
    N_V(t)=sum_{j odd} e_j(V)t^(m−j).

E509's unsigned bounded induction proves P_V(t)=N_V(t)+A_V(t) whenever t>=all v_i. For every public point, therefore, the actual fingerprint equality implies

    U(t)=V(t),
    U(t):=P_X(t)+N_Y(t),
    V(t):=P_Y(t)+N_X(t).

Here U,V denote two ordinary **nonnegative-coefficient arrays** of length m+1; at each exponent there is exactly one corresponding coefficient e_j from one of the original lists (opposite list for odd j). Both arrays have the same leading coefficient e_0=1 at degree m. Strip this common leading monomial from their evaluations by natural addition cancellation. We obtain two nonnegative polynomials a,b of degree at most m−1 such that

    Eval(a,R+j)=Eval(b,R+j)  for j=0,...,m−1.

No negative values, rational coefficients, or interpolation division have been introduced. Our task is to derive literal equality of every coefficient of these two explicit arrays with feasible proofs.

## 3. Positive forward-difference transform

For a nonnegative coefficient array a=(a_0,...,a_d) in ascending degree, define

    (Da)_j = sum_{k=j+1}^d binom(k,j) a_k      (0<=j<d).

Allow fixed zero padding up to length m+1; Da has degree at most d−1 (the all-zero array if d=0). Its arithmetic uses the Pascal binomial table through row m, with edge values one and the ordinary sum recurrence. That table is size O(m²), entries <=2^m by induction.

For any nonnegative integer t the **unsigned** identity is

    Eval(a,t+1)=Eval(a,t)+Eval(Da,t).

Proof: for each k, the finite binomial expansion gives (t+1)^k=Σ_{j=0}^k binom(k,j)t^j. This identity has a direct bounded inductive implementation with the actual Pascal table: multiply the previous row's sum by t+1, shift/add its two term lists, and group identical t^j powers by the Pascal recurrence. Build the powers t^0,...,t^m by the explicit repeated product list. Summing the identity multiplied by each charged a_k and regrouping the finite double sum gives the coefficient update formula; the j=k contributions are precisely Eval(a,t), all remaining contributions Eval(Da,t). All operations are natural addition/multiplication, and the finite reindexing is checked by prefix-sum identities over the actual rectangular table (out-of-range entries zero). In particular this proves the displayed equation without ever storing a signed forward difference or dividing by an integer.

If a,b have equal evaluations at two consecutive points t,t+1, the displayed equations and natural addition cancellation give Eval(Da,t)=Eval(Db,t). Thus equalities at d+1 successive points R,...,R+d propagate, by applying this implication d times, to the equality

    Eval(D^d a,R)=Eval(D^d b,R).

Both transformed arrays are constant, because D removes at least one degree. Also for any array with degree at most h, its transformed coefficient at degree h−1 is exactly h times its coefficient at h: only the k=h term contributes, with binom(h,h−1)=h by Pascal induction. Repeating through h=d,d−1,...,1 shows

    (D^d a)_0 = d! a_d,    (D^d b)_0=d! b_d.

Here d! is the actual iterated bounded product of positive integers 1,...,d, with 0!=1. Positivity and injectivity of multiplication by a positive natural integer follow from ordinary order/distributivity (if a<b then c a<c b for c>0). Hence d!a_d=d!b_d implies a_d=b_d. This argument handles d=0 directly without taking differences.

## 4. Descending coefficient extraction, with polynomial bit budget

Starting at d=m−1 and using the equalities supplied in §2, apply §3 to conclude equality of the degree d coefficients. Strip that identical top monomial from all current evaluation equalities by addition cancellation. Retain the first d points (or retain all points harmlessly), and apply the same argument at d−1. Descend to degree zero. The resulting literal conclusions give U and V coefficient equality in every degree, including their previously stripped monic terms, hence

    e_j(X)=e_j(Y) for every j=0,...,m.

This is a concrete proof-generation algorithm; the outer descent can be unrolled by the EF proof writer for each explicitly charged m. It does not require an unproved general PV theorem about abstract polynomials and roots. The coefficient-transform proof itself uses only fixed bounded prefix invariants and the actual Pascal identities.

We record a conservative explicit bit bound for every proof-only array. Put u=m(r+1), v=ceil(log₂(m+2)), and choose

    H=4(m+1)^2+4(m+1)(r+v+2).

Initial coefficient <=2^u. One D step has at most m terms per entry, each binomial coefficient <=2^m, so it grows the coefficient bound by a factor <=2^{m+v}. At most m iterations are ever used in a descending subproblem, hence all coefficient entries are <=2^{u+m(m+v)}. Evaluation uses t=T_j<2^s, at most degree m, and at most m+1 summands, so magnitude <=2^{u+m(m+v)+ms+v}; the same bound times at most a fixed factor suffices for the compared sums and Pascal multiplication temporaries. Positive factorials are <=m^m and fit. The stated H exceeds these logarithms with slack. This also bounds the paired even/odd sums and exact signed-magnitude products of E509's root evaluation at original x_i (<R<T_j). Each multiplication can have a temporary doubled width and prove its resulting bound before taking the fixed output width. Thus there is no modular wraparound. The number of arrays, coefficients, evaluation points and finite difference iterations is polynomial in m, and H is polynomial in m+r. A naive repeated recomputation per degree is allowed; no fast interpolation algorithm needed.

## 5. Literal feasible proof status

All arithmetic above is concrete natural integer addition, multiplication, order/cancellation and bit-vector array evaluation. The proof generation is in the fixed-PV-proof-to-EF framework used by E509/PI199/E461 and L89/L92: a fixed verified bounded computation with its ordinary open correctness lemmas gives polynomial-size literal propositional proof translations under the actual chosen gate encodings. We do not apply that principle to an unproved general factorization or interpolation assertion.

For the present fixed lemmas, the coefficient prefix recurrence and its even/odd expansions are already E509; §3 additionally uses the Pascal-table recurrence and bounded natural monomial binomial proof just described. Their correctness lemmas have fixed bounded array/length-induction proofs: input arrays and powers are explicitly charged; a local step proves the Pascal/shift identity or updates a prefix sum by a specified term, and a Boolean scan collects the bounded cell conditions. The entire recurrence is polynomially computable with the proved uniform bit budget. Show leading coefficient times h via the actual Pascal binom(h,h−1)=h lemma (induct on h), and the d! identity via the same actual repeated-product recurrence. The fixed arithmetic cancellation identity is elementary PV order/distributivity, as above. These give fixed bounded cornerstones for propositional translation, not a family of assumed hard algebraic tautologies.

In a literal EF derivation introduce hygienic proof-only extension gates for coefficient cells, Pascal values (or use their computed concrete constants), prefix powers, evaluation/sum cells, D iterates, and factorial values. For every needed degree/point, instantiate the foregoing fixed bounded proof lemmas under the actual gate definitions with the H bound or larger charged intermediates. Use adjacent evaluation equalities and natural cancellation to derive successive difference-value equalities; at each descending step use the constant/factorial identity, derive the coefficient equality, and cancel the top term in the old value equalities. This is at most polynomially many applications of fixed verified identities, with polynomial gate arrays and EF proof overhead. All public points are explicit binary constants. No repeated expansion of large extension formulas occurs. In particular the implication from the literal m fingerprint equality gates to literal e_j equality gates has a uniform polynomial EF construction in the charged m,r and arithmetic circuit encodings. This is the proof-specific replacement for assuming a short proof of Vandermonde nonsingularity or monic polynomial uniqueness.

## 6. Actual record presence and refutation transport

Once coefficients agree, apply E509 §§2–4 at the symbolic point t=x_i, even though this may be smaller than some guessed record y_j. For every list W, its even/odd sums satisfy

    |P_W(t)−N_W(t)| = product_j |t-w_j|,

proved by E509's unsigned paired recurrence and the four cases of order of P,N and t,w. The original list X has zero magnitude because x_i occurs there. Same coefficients force equal paired values for Y, whose magnitude must be zero. A product of natural nonnegative factors is zero iff some factor zero, checked by the bounded scan of literal bit equalities; this proof only uses elementary positivity and actual prefix products. Thus derive

    OR_{j=1}^m (x_i=y_j)

for every actual input occurrence. All proof gates fit the bound of §4. Complete-record equality entails equality of each individual field by literal bit projection. We do not need full multiplicity factorization in the EF proof. Input IDs are unique in PI208's encoding; presence of each of m such codes in m slots gives the standard unique sorted extension, but that extra pigeonhole claim is not a proof premise for deriving congruence.

**Original to fingerprint-refutation transport (any K).** Work from actual MultiProd_K(G), define original E variables as color equality gates and retain actual predicate bits. Original equivalence axioms follow from the bit tests. For each original same-symbol pair with equal argument key, derive both record presence disjunctions, split over their polynomially many output positions. They carry the equal base key. Actual adjacent sorted-by-(key,ID) constraints and finite lexicographic transitivity imply every intervening output key agrees. The literal adjacent same-key payload constraints propagate equal payload to the two outputs, hence to the original record pair. This is E509's original structural congruence proof, now with the consecutive-point presence lemma instead of base-block uniqueness. Actual formula-root translations are local as E493. Replay any supplied EF refutation of the original pairwise ground CNF under these extensions to refute MultiProd_K(G), with polynomial overhead. This direction needs only membership and no inferred source occurrence permutation inside the product encoding.

**Fingerprint to original-refutation transport (K>=n).** Work from actual pairwise ground CNF, choose minimum-related-index labels (legal for palette K>=n). Interpret each guessed Y list by the actual bitonic sorting network on the corresponding X records, compare total key with ID tie break. E493 proves sortedness and copied complete-record provenance with feasible EF proofs; actual original pairwise congruence implies all adjacent agreement clauses. To derive the fingerprint equality at each public T_j, use the fixed bounded prefix-product swap identity from E509: swapping two positions preserves the product of (T_j−record) factors by concatenation, associativity and commutativity. Each actual comparator either swaps complete records or copies, so the product identity follows through the polynomial number of actual comparator stages. Repeat for all m explicit points, still polynomial. If padding rows are used internally, sort real flags first and remove the known dummy suffix with its identical positive products by elementary positive cancellation, exactly E509; maintain real flag count under swaps or include fixed padded lists consistently. Thus all interpreted consecutive-point formula clauses are derivable from the original structural ground clauses and corresponding formula roots. Replay any given MultiProd_K(G) EF refutation using hygienic fresh names for interpretations to refute the original pairwise CNF with polynomial overhead.

The actual EF encoding and arithmetic comparison/product implementations are fixed as specified; arbitrary unverified externally produced circuits would need their own verified computation bridges. The overhead may significantly exceed the tested m-product circuit. No quasi-linear proof transport is claimed.

## 7. Original support and scope

Both simulations preserve separate actual formula-root support: all new coefficient, difference, sorting, comparison and congruence proof steps are structural and assert none of the genuine no-witness formulas. Derivation of any translated original imposed formula uses its own matching asserted root. At K=n, a supplied literal EF refutation of the direct-term MultiProd_K(G) thus yields an original literal EF refutation supported on the same actual no-witness roots, and E485 extracts a genuine bare PV original L₂ proof and corresponding finite first-passing selector in polynomial charge. Padded-clock support is likewise preserved, with PI203 effective extraction. The converse transport from original refutations to the smaller-palette encoding also works, but a refutation at K<n alone cannot be lifted to the original all-pairs CNF.

This gives the sought proof equivalence for the smaller numeric fingerprint alternative, not just standard injectivity of the m-point evaluation map. It does not prove a useful all-stage decomposition, a proof-size bound for arbitrary inconsistent ground packages, or standard/true-refuter/nonproof implications. Original bare PV₁ nonproof remains open; fixed quadratic L₂ is not full P≠NP.

For the proof-only deterministic padded sorter of length m'≥m, maintain each full padded point product in sufficiently widened proof arithmetic (at least m'·ell+1 bits for maximum factor width ell; the stated global proof bound H suffices), and cancel the genuine positive dummy factors before returning to the literal m-record product widths. Also the whole-record provenance permutation preserves the distinct fixed input IDs, so nondecreasing (semantic key,ID) order is strict on consecutive genuine records. These are polynomial proof-only derivations and do not change any literal evaluation constraint or the original no-witness support.
