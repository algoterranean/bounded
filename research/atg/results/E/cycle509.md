# E509 — Feasible bidirectional EF transport for exact product-fingerprint congruence

Loop 34. Dependencies PI203/L468 actual ground packages; E485 direct-term extraction; L492/E493 deterministic sorting, literal EF transports and fixed PV-to-EF compiler (PI89/L92/PI199). PI207's proposed alternate certificate guesses a sorted permutation and checks one exact integer polynomial-evaluation product. We show how, for a power-of-two evaluation base, to obtain polynomial literal EF proof transport in BOTH directions without assuming feasible unique factorization or root-factorization proofs for general arithmetic circuits. The key is a bounded unsigned coefficient expansion and block decoding, followed by one-record-at-a-time exact root evaluation. Original native W, actual PV ground formulas, and fixed quadratic clock unchanged.

## 1. Exact encoding and bit budget

Work with each separate function/relation symbol list of actual record occurrences from L492. Each record has its actual key tuple of argument color labels, payload (result label or predicate bit), and an injectively encoded original occurrence ID (this is optional for the proof of pairwise consistency below but gives the parsimonious uniquely sorted arrangement). Concatenate these fixed-length fields to an unsigned r-bit complete record code. Include any flag convention in this encoding if needed. Let m>=1 be occurrence count; empty lists impose nothing. For the actual input records X=(x_1,...,x_m), guess m complete output records Y=(y_1,...,y_m) of the same width; require adjacent lexicographic order by (key,ID) and adjacent equal **base key** agreement of payloads. Use the literal deterministic comparison/equality circuits; if a dummy flag is included, treat real/dummy and ID exactly as in the chosen list convention. For a list with no dummy records all are real.

For R=2^r and b=m(r+1)+2 set B=2^b. Require

    A_B(X)=A_B(Y),   A_T(V)=product_{i=1}^m (T-v_i)   when T>=all v_i.

For T=B every factor is a positive ordinary integer. Use exact bit circuits for B-v_i and multiplication with width D=(m+1)b+2, or a fixed larger polynomial width. The actual product has magnitude <B^m (when a factor equals B, <=B^m), so D suffices. The corresponding deterministic ordered Tseitin gates, adjacent constraints and actual term-root color encoding make a concrete product CNF PProd_K(G). Output records are independent guessed bits, while all arithmetic/comparison gates are deterministic. ID inclusion gives injective actual complete input record codes; sorting by (key,ID) fixes their unique order. We will not rely on that uniqueness for proof transport against the original all-pairs ground CNF.

This is a precise specialization to power-of-two B of the general integer-base proposal. The polynomial proof below uses literal bit-block decoding; it is not asserted for an arbitrary opaque multiplication/exponent circuit or arbitrary unverified arithmetic implementation. Equivalent conventional schoolbook addition/multiplication circuits with their fixed verified correctness maps are admissible. All gate arrays, actual syntax, r,m and proof records are charged explicitly.

## 2. Coefficients and a bounded arithmetic expansion proof (no polynomial factorization)

For a list V of unsigned r-bit values define elementary symmetric coefficients e_{i,j} for its length-i prefix by

    e_(0,0)=1, e_(0,j>0)=0,
    e_(i+1,j)=e_(i,j)+v_(i+1)e_(i,j−1),

interpreting indices outside 0..i as zero. Write e_j=e_(m,j). This is the actual explicit O(m²) arithmetic recurrence, not a symbolic choice of roots. Every coefficient is nonnegative and <=2^{i(r+1)}: induction uses 1+v<=2^{r+1} and the two preceding bounds. Thus each e_j<B, with large slack. Even at intermediate i every recurrence cell fits b bits (and may use a larger charged multiplication temporary before equality). The recurrence arrays can be computed with polynomially many bounded binary arithmetic gates.

For any nonnegative T, define the nonnegative even/odd coefficient sums at prefix i,

    P_i(T)= sum_{j even} e_(i,j) T^(i−j),
    N_i(T)= sum_{j odd} e_(i,j) T^(i−j).

The coefficient recurrence gives

    P_(i+1)=T P_i + v_(i+1) N_i,
    N_(i+1)=T N_i + v_(i+1) P_i.

These two identities follow by splitting the updated sums into the old-j term and the shifted j−1 term, whose parity reverses. They have direct bounded array proofs: induction on the charged coefficient-sum index with the fixed sum/shift equations suffices; alternatively calculate P,N recursively and prove equality to the displayed sums by this invariant. All powers of T are computed as the explicit list of repeated multiplications (i<=m), not exponentiation at an uncharged binary exponent. When T<=B, each coefficient sum is bounded by (T+R)^m <=(2B)^m, and D=(m+1)b+2 exceeds the required m(b+1)+1 bits because b>m. The same bound follows directly by induction from P+N=(T+v)(previous P+N). Thus no wraparound or arithmetic truncation occurs.

For T=B, let A_i be the ordinary prefix-product of positive factors B−v. Induction on i proves P_i(B)=N_i(B)+A_i: for the induction step substitute P_i=N_i+A_i into both recurrence equations, giving P_(i+1)=(B+v)N_i+B A_i and N_(i+1)=(B+v)N_i+v A_i, so their difference is (B−v)A_i. All subtractions occur only under a known nonnegative inequality; this proof uses natural integer distributivity, not signed factorization.

Now assume A_B(X)=A_B(Y). The proven identities imply the exact nonnegative equality

    P_X(B)+N_Y(B) = P_Y(B)+N_X(B).

Each side has exactly one coefficient at each place B^(m−j): for even j choose e_j of the corresponding P list and for odd j choose e_j of the opposite N list. (There is no addition of two coefficients in the same digit block.) All coefficients are < B=2^b. The ordinary sum of these shifted disjoint b-bit blocks is literally the corresponding b-bit concatenation, with leading zero blocks allowed: prove by Horner append of one b-bit coefficient to the previous blocks, since its bound prevents overlap or carry. Equality of the two integer sums gives equality of each b-bit block by the fixed extraction operation. Therefore

    all j=0,...,m: e_j(X)=e_j(Y).

This is a feasible explicit coefficient equality argument. We do not reason from the standard uniqueness of a polynomial's multiset of factors, or from uniqueness of integer prime factorization. The choice of power-of-two evaluation base allows direct fixed-width bit slices instead of any unbounded division reasoning.

## 3. Actual record membership from evaluation at one input code

Fix any original index i and T=x_i. Now T may be below some other record, so the §2 positive-product identity at B is not applied unchanged. Let

    M_h(T)=product_{j=1}^h |T-v_j|.

Use the same even/odd sums P_h,N_h. Induction on prefix h proves the natural-number disjunction

    P_h=N_h+M_h OR N_h=P_h+M_h.

Equivalently the absolute difference of the two nonnegative sums is the magnitude product. For the next h, there are four cases: whether P_h>=N_h and whether T>=v_(h+1). If P=N+M, the substitution used in §2 yields P'=(T+v)N+T M and N'=(T+v)N+v M; whichever of T,v is larger determines the new orientation and magnitude |T−v| M. The symmetric case N=P+M exchanges P and N. Zero magnitude is allowed in both orientations and the assertion remains correct. This proof uses only bounded natural arithmetic, parity-split recurrences and explicit order cases. Also M_h=0 iff at least one factor |T−v_j|=0: induction uses elementary exact natural multiplication (product of two positive naturals is positive, one zero gives zero). If a Boolean scan AnyEq(T,V) tests whether any v_j equals T, the exact bounded induction proves M_m=0 iff that scan returns true.

For X with T=x_i one factor is zero, hence P_X(T)=N_X(T). Coefficient equality from §2 gives P_Y(T)=P_X(T) and N_Y(T)=N_X(T), by the identical explicit coefficient sums. Thus M_Y(T)=0, and some y_j=T=x_i. All relevant magnitudes fit the same charged polynomial budget since T<B. This holds separately for every original index i. Input record membership in the guessed output list is the only multiset consequence necessary for recovering original congruence. In particular we do not need feasible proofs of full multiplicity uniqueness or a symbolic polynomial quotient algorithm. If IDs are distinct, the standard additional fact that m included distinct codes exhaust m output slots gives the intended parsimonious encoding; it is not a proof premise below.

## 4. Why the bounded arithmetic implications have feasible EF proofs

We use the fixed-proof PV-to-EF translation already employed in PI199/E461, L89/L92 and E493: for an open PV correctness statement proved with fixed formulas and the actual fixed FP computation definitions, its explicit bounded propositional translation has a uniform polynomial EF proof writer in the charged represented input lengths, together with the fixed functional circuit/value-row projection implications for those computation definitions. We do not invoke this for an unproved standard arithmetic assertion.

Here the arithmetic statements of §§2–3 have fixed parameterized bounded proofs in that framework. Represent record lists and intermediate arrays by explicitly charged strings, m,r in unary or extracted from their actual supplied records. Every iteration count is bounded by m or its fixed polynomial, including the rectangular m² coefficient table. Register widths b,D have fixed polynomials in m+r (or m r with explicit padded records). The product routine is ordinary exact iterated natural multiplication with a fixed Polytime bit implementation; the schoolbook bit circuits express precisely its bounded steps. Natural addition/multiplication commutativity, associativity, distributivity, order and monotonicity, bit shift/append/projection are their usual elementary PV arithmetic identities. In particular multiplication positivity used in §3 follows from monotonicity and a,b>=1 -> ab>=1, not from number-theoretic factoring.

For clarity, the inductions needed here are bounded **length** inductions on represented prefixes or actual finite list scans: coefficient bound and P,N sum identities keep the claimed equalities in the current prefix/index state; P=N+A or the oriented magnitude disjunction is a fixed Boolean/arithmetic invariant of a prefix; AnyEq has its fixed Boolean recurrence. Inner finite coefficient sums and powers of T are computed by checked prefixes; there is no unbounded universal quantifier in an invariant or exponentiation of a variable binary exponent. As in prior array computations, package simultaneous bounded cell checks in a Boolean scan and use the actual prefix local equations. This gives PV proofs by the same bounded-array / length-induction conservation used in PI89/E469. The natural arithmetic substitution equations in §§2–3 are fixed, independently of m,r and any ground package. A fixed theorem for concrete record width/count parameters may therefore be translated feasibly with the actual circuit definitions and bounds, rather than trying to prove arbitrary circuit algebra identities from a semantic equivalence.

More explicitly, proof-only EF extension arrays compute e_(i,j), powers/prefix sums, signed-magnitude products and Boolean equality scans. The fixed PV theorem bridges give their actual bounded circuit proof obligations, with polynomial overhead by the quoted fixed-proof compiler; all array definitions and proof premises are present as literal gate clauses. For the original A_B product check, use the same fixed multiplication/product gate convention, or include the fixed verified local gate evaluation bridge to that convention. EF proof of the implication from A_B equality to the OR_j (x_i=y_j) follows from §§2–3. Repeat for each i (or generate one fixed bounded list-output proof covering all i). The repeated proof-only arrays remain polynomial in m,r. No proof system is presumed to prove the correctness of an arbitrary external symbolic CAS, or the statement that arbitrary equal product circuits have equal factors. This explicit arithmetic argument is what permits using the earlier translation framework here.

## 5. From original all-pairs refutations to product refutations

Let P(G) be E493's literal original pair-equality ground CNF. Work from the actual PProd_K(G) constraints, introducing all original ground E_(t,u) as proof-only bitwise color equalities, all relation bits unchanged. Reflexivity/transitivity and equivalences of actual ground formula roots have the same feasible derivations as E493. To prove any original pairwise congruence implication for actual records x_i,x_k with equal argument key, §§2–4 supply the literal presence disjunctions OR_j (x_i=y_j), OR_h (x_k=y_h). Case split over the polynomially many possible j,h. The equality of complete record codes implies equality of each original field by fixed bit slices. Thus the two corresponding guessed output rows have equal base key. By their actual sorted-by-(key,ID) adjacent order constraints and elementary lex-order transitivity, every intervening row has the same base key (for real rows the real/dummy convention also respects this prefix). Then adjacent equal-base-key agreement propagates payload equality. If j=h the result is immediate. This derives the actual original E result equality or relation predicate agreement. Repeat over all actual pairs; this is polynomial in the charged formula size, even if the output encoding is smaller.

So every original literal structural clause is derivable under the interpretation from the actual product check and adjacency/sortedness. Actual formula-root assertions are translated **individually** from their matching roots. Replay a supplied EF refutation of P(G) with fresh interpretation extension names to obtain an EF refutation of PProd_K(G) with polynomial overhead. This direction uses record presence only, no symbolic multiplicity/univariate factorization theorem. It holds for any K>=1 because an actual color assignment determines an original pair equality relation.

## 6. From product refutations to original all-pairs refutations (K>=n)

Work from P(G), introduce minimum-related-index labels as in E493 §3 (these are legal labels for K>=n). For each actual record list, define the guessed Y fields by the actual outputs of a bitonic sorter on the interpreted X records ordered by (key,ID). E493's threshold argument proves sortedness, and record source tags track complete-field provenance. The actual original pairwise congruence yields every adjacent payload implication by input-record provenance and original congruence, as before. All local gate definitions of the product CNF under the interpretation are identities. We need its actual product equality, not mere standard multiset equality.

Use the fixed bounded iterated-product swap identity: swapping two positions in a charged list preserves A_B. Indeed split the list into prefix, the two distinguished factors separated by a middle block, and suffix. The exact iterated multiplication obeys the concatenation identity by bounded prefix induction; associativity and commutativity of natural multiplication then interchange the two factors while leaving the rest unchanged. This is another fixed open bounded proof with all intermediates fitting D and has the feasible propositional translation of §4. For each actual sorter comparator, its two switch branches either copy or swap two complete records. Maintain proof-only product arrays for consecutive network states; the fixed swap implication and local branch equations give equality of their products. Transitivity along the polynomially many comparators proves A_B(X)=A_B(Y). If sorting uses power-of-two dummy padding but the product list contains only m real rows, maintain the product identity on the padded list and use the common positive product of fixed dummy factors for cancellation (natural multiplication by a positive number is injective, elementary PV arithmetic). Also maintain the count of real flags by the same swap argument applied to their sum; sorted flags put exactly m real rows first, proved by the exhaustive m'+1 binary cut patterns of a monotone flag sequence and its fixed count. Alternatively include fixed distinct dummy records directly in both fingerprint lists; then no removal/cancellation is needed. All these arrays and proofs are polynomial; no factorization premise.

Hence every interpreted product formula clause is derivable from P(G). Replay any supplied EF refutation of PProd_K(G) with fresh names for these sorting/arithmetic extensions to refute actual P(G) with polynomial overhead. There is no exponential circuit expansion from proof substitution: interpreted Boolean variables become fresh extension names with their definitions and derived local clauses, as E493.

## 7. Certificate consequence and scope

Combining §§5–6 gives polynomial literal EF refutation simulations both directions for the described power-of-two exact fingerprint encoding at K=n (also K>=n), under the fixed bounded computation/proof translation framework already used in the project. The arithmetic bridge is explicit and uses no presumed feasible general polynomial or prime factorization. With arbitrary smaller K, only §5 necessarily transports a refutation, as in E501.

All formula-root translations are individual and structural proofs use no actual bad-type formula assertions. Thus separate genuine no-witness root support is preserved in both directions. At K=n the transport of a supplied direct-term product-CNF refutation followed by E485 yields a genuine bare original L₂ proof and its certified finite term selector supported by the actually used no-witness terms, in polynomial charged syntax/proof overhead. Padded-clock variant retains PI203's effective extraction. This is not a claim of a near-linear EF translation; large proof-only coefficient/evaluation/record-sorting arrays are allowed. Even if the product encoding is structurally attractive at the level of high-level arithmetic relation scopes, its bit graph may have large width. We do not infer an all-stage decomposition, any actual stage satisfiability, or original PV₁ nonproof. Fixed quadratic L₂ is not full P≠NP.

For PI207’s strict sorted (key,ID) requirement, the proof-only whole-record provenance/tag preservation also proves all output IDs pairwise distinct, because the actual input IDs are fixed and distinct and every comparator conditionally permutes them. Nondecreasing lexicographic (key,ID) order therefore implies strict order for adjacent records, with a polynomial literal disjunction/equality proof.

For the proof-only padded bitonic sorter of length m'≥m in §6, the maintained full padded integer product uses widened proof-only accumulators of width D'≥m'b+1 (for example (m'+1)b+2), with the same fixed base B determined by the genuine record count m. Positive fixed dummy-factor cancellation then recovers the real m-record product, which fits the literal width D. This polynomial auxiliary widening is necessary to avoid a proof-only overflow and does not change the actual fingerprint CNF.
