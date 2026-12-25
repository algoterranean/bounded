# G623 — One-hot equality quotient: exact fixed-order rank pullback and an actual parity-symmetry obstruction

The target is PI203/G591's complete actual nested finite ground diagram, not a standard evaluation of the native selector at ordinary e. G615 showed why the raw full equality transitivity CNF has a giant equality block under any small running-intersection interface. This memo gives an exact replacement that removes those raw transitivity constraints **with a bounded-degree proof/rank transport**, and identifies its remaining unbounded-support/label obstruction. No uniform dual existence under P≠NP is proved.

## 1. Exact label encoding of the actual term quotient

Fix an actual finite stage C_N with t distinct named ground terms and its literal equality, relation, gate variables, all genuine formula/type roots and actual function/relation congruence clauses. Take q≥t class labels. For each term a introduce q Boolean variables X_(a,l), 1≤l≤q, in the squarefree Boolean ring over F2. Impose

    h_a = 1 + Σ_l X_(a,l) = 0,
    h_(a,l,m) = X_(a,l) X_(a,m) = 0     (l≠m).

The first equation forces odd cardinality, the second at most one, so exactly one label is selected. Define the equality replacement

    e_ab = Σ_l X_(a,l) X_(b,l).

On a satisfying one-hot assignment this is 1 iff the two named terms have the same class label. Keep all original non-equality Boolean variables (relation atoms and Tseitin gates). Let σ be the substitution homomorphism replacing every original equality atom E_ab by e_ab and leaving those other variables unchanged. This is a well-defined Boolean-ring homomorphism: every multilinear F2 polynomial is idempotent in the Boolean quotient (square and reduce), so the target images satisfy x²=x automatically. Both directions of equality are represented by the same symmetric e_ab.

Retain the substituted falsity polynomial σ(f_c) for **every** original clause except pure structural reflexivity, equality symmetry (if explicit) and transitivity. In particular every actual function or relation congruence clause, equality-valued genuine root or guard, type exclusion, and gate definition stays, even if it becomes a nontrivial polynomial. Every original satisfying assignment defines an equivalence partition, can choose distinct labels for its at most t classes, retains the other Boolean values, and satisfies the label system. Conversely any satisfying label assignment induces a genuine equivalence relation and satisfies all the retained original clauses by substitution; removed pure equality axioms hold automatically. Thus the full substituted polynomial system is SAT-equivalent to the exact original literal stage. It is only an alternative finite encoding, not a new PV language or a standard numerical interpretation of c.

## 2. Removed equality clauses have explicit bounded-degree derivations

In the Boolean quotient e_aa=Σ_l X_(a,l), hence the reflexivity falsity indicator 1+e_aa is exactly h_a; equality symmetry indicators are identically zero. For three distinct names a,b,c, the transitivity clause falsity indicator is

    e_ab e_bc (1+e_ac).

Expand the first product:

    e_ab e_bc = T + R,
    T = Σ_l X_(a,l)X_(b,l)X_(c,l),
    R = Σ_(l≠m) X_(a,l) X_(b,l) X_(b,m) X_(c,m).

Each monomial of R is an actual at-most-one generator h_(b,l,m) times a degree-two multiplier. Hence R(1+e_ac) belongs to the span of those degree-two generators with multiplier degree≤4 (total≤6). Meanwhile in T(1+e_ac), for each l the term with matching label l in e_ac cancels the degree-three term of T by idempotence. Every remaining term with label n≠l contains X_(a,l) X_(a,n), an at-most-one generator, times a multiplier of degree at most three. Therefore e_ab e_bc (1+e_ac) has a literal polynomial identity as a sum of one-hot generators times monomials of total degree≤6, uniformly in q. E597 emits transitivity for distinct named terms. If another presentation retains repetitions, a=b or b=c gives zero because e²=e and e(1+e)=0; a=c gives e_ab(1+e_aa), a multiple of h_a of degree≤3. No high-arity function congruence has been eliminated by this calculation.

There is a crucial resource distinction: degree is bounded uniformly, but the expanded number of terms can grow polynomially in q (for this fixed-degree identity). This is not a claim of bounded support cardinality or a constant-size original primal tree decomposition.

## 3. Exact fixed-order rank pullback

For a fixed ordinary k, make a degree-based Boolean polynomial Macaulay system on these label variables (and retained relation/gate variables). Include all one-hot equations and, for every original **retained** clause with |vars(c)|≤k, its substituted polynomial σ(f_c). Define B_(N,2k) as the span of monomial multiples of these generators with multiplier degree plus generator degree at most 2k. Equivalently one may include more transformed clauses whenever their degree fits; the stated smaller set suffices. Larger original clauses are not permanently deleted from the full SAT encoding; they do not contribute at this chosen original G591 order. All arithmetic occurs in the Boolean quotient, reducing product powers to squarefree monomials.

Suppose a normalized linear functional Λ on label-space monomials through degree 2k annihilates B_(N,2k). Then define an original-space functional λ on all squarefree monomials through order k by

    λ(x^S)=Λ(σ(x^S)).

Every equality atom replacement has degree≤2 and other atom degree1, so this is defined on its whole stated domain. Normalization λ(1)=1 follows.

**Claim:** λ is a G591 order-k dual of the *actual original* literal C_N. Indeed take any original G591 column x^M f_c with |M∪vars(c)|≤k. If the multiplier includes a variable occurring positively in c, it is zero by x(1+x)=0; if it includes negatively occurring clause variables they are redundant by x²=x. A tautological clause is zero. Thus restrict without loss to M disjoint from the r=|vars(c)| clause variables and |M|+r≤k. If c is retained, σ(f_c) has degree≤2r by the explicit substitution, and every monomial of σ(x^M) has degree≤2|M|; their multiples belong to B_(N,2k). If c is pure reflexivity, symmetry or transitivity, use §2's identity of degree at most 2r (transitivity on distinct names r=3). Multiplication by the substituted remaining M has degree cost at most 2|M|, so each resulting original one-hot-generator multiple still lies in B_(N,2k). Since σ is a homomorphism, all original columns evaluate to zero under λ, as claimed.

Thus an exact endpoint-sufficient geometry target is now:

    For each fixed ordinary k, cofinally many complete actual stages
    have a normalized degree-2k label-space dual annihilating B_(N,2k).

Its proof under P≠NP would imply G591 and therefore actual bare PV₁ ⊬ original L₂ by PI203, with no fixed-dual extension premise. Conversely if all stages are SAT, the full label assignment constructed in §1 gives such a dual by evaluation. This is a legitimate alternate coefficient-space target; the constant factor in order does not grow with the number q of possible class labels. A binary-ID implementation would instead have equality degree depending on log q, so its straightforward substitution would not give this fixed-order pullback.

For q=t, fixed k, the label variable count is O(t²) plus original non-equality variables; one-hot pair generators are O(t³), and expansion of any retained original r≤k clause has at most (q+1)^r terms up to constants (Boolean reduction can reduce this). The monomial spaces at degree 2k are polynomial-size in actual stage syntax for each fixed k but with larger exponents. The exact-one polynomial already has q variable support, e_ab has up to 2q variable support, and transformed clause sums can spread across label arrays. Thus the proof uses **polynomial degree**, not a bounded number of variables per generator. It does not magically give G615 bounded interfaces or a smaller actual solver. Function/relation congruence and actual arithmetic/type constraints remain to be handled; their label interactions can still be large. In particular the new rank separation statement has not been proved from P≠NP.

## 4. Actual barriers: unbounded labels and F2 orbit averaging

A fixed number q of class labels cannot in general encode the cofinal actual PV ground sequence. For each fixed integer m, ordinary named numerals 0,...,m are provably pairwise distinct using actual arithmetic axioms. By the universal proof/ground-instance convention of PI203 (or direct inclusion of those provable ground consequences), a finite actual stage contains enough genuine constraints to force all these named numerals distinct. These requirements persist; no q smaller than the number of forced distinct terms works. Thus replacing the raw equality giant bag by a universally constant palette loses genuine ground diagrams. Using q=t avoids this, but has the unbounded support and array sizes above.

More sharply, **full label-permutation invariance of the F2 dual is itself impossible** on actual later stages. This is not merely a complexity objection to computing an invariant dual.

The actual reviewed L596/arith597 manifest already forces the genuine distinctness 0≠S(0): 0≤0 is a genuine root; S(0)≤0 iff (0≤0∧0≠0) is a genuine root; actual reflexivity and relation congruence imply equality S(0)=0 would make those relations agree, contradiction. Thus every satisfying Boolean assignment of that actual finite CNF has E_(0,S(0))=0. In the full finite Boolean ring this yields an original literal Macaulay identity of the polynomial E_(0,S(0)) in its clause ideal: multiply the polynomial by 1+∏_c(1+f_c), the indicator of some violated clause, since the polynomial vanishes on every satisfying assignment. Expand as in G591. This finite proof has some fixed ordinary union order k₀ (at most the number of Boolean variables of that finite arithmetic stage, and enlarge to ≥1). In the actual cofinal ground-stage setting one can also choose the finite genuine arithmetic instances proving this disequality directly; all such instances persist. By §3's exact column-level transfer, e_(0,S(0)) lies in the label-space span at degree 2k₀ on every later stage retaining them, independently of q. Hence any such normalized label dual Λ satisfies Λ(e_(0,S(0)))=0.

Now write A_l=X_(0,l), B_l=X_(S(0),l). Exact-one generators for these two terms imply

    Λ(Σ_l A_l)=Λ(Σ_l B_l)=1,
    Λ(Σ_(l,m) A_l B_m)=1.

The second equality follows by multiplying one linear generator by each variable of the other group and summing (degree two), then using the other's linear constraint. Subtract the diagonal equality zero to get

    Σ_(l≠m) Λ(A_l B_m)=1.

If Λ were invariant under every simultaneous permutation of the q label names, all ordered off-diagonal pairs (l,m) would have the same value, since the permutation group is transitive on such pairs. Their sum is then q(q−1) times that common F2 value, which is zero for any integer q. Contradiction. For even q even the single-term linear exact-one normalization already contradicts full invariance. Thus one cannot harmlessly average normalized characteristic-two local moments over arbitrary class relabelings or retain only full permutation-orbit values, even on genuinely satisfiable arithmetic subdiagrams. This barrier is anchored in actual genuine distinctness, not an invented bad type. It does not rule out noninvariant duals, other fields with their own exact transports, or a different normalization tracking ordered labels; those require new work.

## 5. Strategic conclusion

The replacement does achieve one nontrivial proof-sensitive goal: removing the raw complete equality triangle constraints with a fixed factor-two degree pullback, while preserving every actual root and nontrivial operation/relation constraint. But the label number must grow, the support blowup persists and naive symmetric F2 compression fails on actual verified arithmetic. There is no proof that the transformed system has a cofinal normalized dual from P≠NP, nor a verified small-interface proof normalization that resolves its remaining constraints. Hence this is an exact alternate algebraic target and a concrete obstruction to its obvious simplification, not a solved normalization or progress claim of independence. No synthetic geometry or numerical toy control is introduced.
