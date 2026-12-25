# E995 — A prescribed nonlinear affine relation ideal, with a non-linearly-representable algebraic matroid in an endpoint cut

## Main result

E985 gave a simultaneous free-to-linear-matroid profile. The stronger construction here realizes the complete relation ideal of **any separately fixed polynomially parametrized affine variety**, after a genuine retained polynomial translation, in a canonical Z800/Z820 PV₁/TV⁰ cut, while the same fixed series family is freely algebraically independent in standard arithmetic. Every proposed literal polynomial relation is decidable by an actual finite algebraic substitution in the cut using the designated polynomial package. Every nonrelation has an actual small unary index and full nonzero-coefficient certificate; every relation has all genuine zero-coefficient certificates even at compressed binary indices. A fixed Gröbner basis also gives actual polynomial-size ideal membership certificates for all retained relations, with degrees and number of generators genuinely accounted for.

In particular, the resulting algebraic-independence matroid need not be linearly representable over ANY field. A classical 11-element Ingleton polynomial parametrization over F₂ gives genuine Fano and non-Fano restrictions in the very same cut, although all 11 series are standardly freely independent. This uses real nonlinear constraints rather than additional rank-only variations.

Parameters (field, number of series, fixed parametrizing polynomials) are separately ordinary standard constants. The quantified candidate relations have literal dense degrees or unary monomial exponents as in E985, not arbitrary arithmetic-circuit encoding. This is a new exact model profile built on the previous feasibility mechanism; no claim of a non-size-barrier mechanism, arbitrary affine nonparametrizable varieties, or conventional P versus NP independence.

## 1. Standard series and finite coefficient algorithms

Let k=F_p, with fixed p. Fix r robust directions and s eventually polynomializing directions from E985 §1:

    N_l=p^(2^l), R=r+s, k_1=1, k_(j+1)=N_(R(k_j+1)),
    B_i=Σ_(k≥1) X^(N_(Rk+i))                      (0≤i<r),
    A_i=Σ_(j≥1) X^(N_(Rk_j+r+i))                   (0≤i<s).

Fix any f_i(X,Z) in k[X,Z_1,…,Z_r], 1≤i≤s. The target family is the actual formal series

    C_i(X)=A_i(X)+ f_i(X,B_1(X),…,B_r(X)).

The f_i are fixed polynomials, of separately fixed degree and actual coefficient size. These series have genuine FP binary-index coefficient algorithms by composing with the polynomial substitution and E985 digit DP. More generally for ANY retained candidate P(X,Y_1,…,Y_s) of literal size L_P, expand P(X,A+f(X,B)) as a polynomial in the fixed r+s variables A,B and X. There are only polynomially many possible monomials with individual exponent at most D=O(1+h+d), where h and d are respective X and total Y-degree bounds of P. Substitution and ordinary dense convolution with actual mod-p coefficient arithmetic use fixed polynomial time and space in L_P, including the genuine full computation trace. Then each term is evaluated at the binary index by E985 §5's actual carry and multinomial DP: states track assigned ordered factors of each fixed variable and the base-p carry; transition multiplicity is a genuine binomial coefficient mod p. That DP has polynomial state count in D and digit count. The complete coefficient computation is a polynomial-time actual algorithm on (P,n), in both compressed binary and unary index presentations. No fabricated traces, oracle coefficients, or materialization of an exponentially large prefix.

The standard family C is algebraically independent: the substitution from k[X,Y] to k[X,A,B] is injective (translation of independent A variables by f(X,B); inverse translation over the polynomial ring in B), and the family (A,B) is genuinely jointly independent over k(X) via E985's elementary gap calculation. Thus every standard nonzero P has some actual nonzero coefficient of P(X,C). Since adjoining X to coefficients makes a domain, this is precisely ordinary algebraic independence over k(X) after denominator clearing.

## 2. Exact translated relation ideal in one actual cut

Use E985's common actual nonstandard dense truncation package a_i(X) of the A_i, literal total length L. Its first omitted support H exceeds 2^((L+2)^c) for every ordinary fixed c in the designated elementary extension; all actual A_i coefficient computations therefore agree with a_i for all retained binary/unary indices. In that same length-initial cut each B direction remains robustly algebraically independent for literal candidate polynomials (E985 §3).

For EVERY retained polynomial P, form the actual finite polynomial

    Q_P(X,Z)=P(X,a_1(X)+f_1(X,Z),…,a_s(X)+f_s(X,Z)).

If P has X-degree h and Y-total degree d, then Q has X-degree ≤h+d max_i(max(deg a_i,deg_X f_i)) and Z-total degree ≤d max_i deg_Z f_i. Both are polynomial in L+L_P; since r is fixed, the entire actual dense polynomial expansion and arithmetic certificate are polynomial size in L+L_P and retained. This is an ordinary exact polynomial arithmetic identity, transferred to the ambient elementary extension, not an assumed internal elimination theorem.

If Q_P=0 as a literal polynomial, then for every retained n the actual value of the coefficient [X^n] P(X,C) equals zero. To see this even at a binary index far beyond physically represented unary lengths, every index m≤n has a binary representation of length at most |n| and is within the same designated agreement horizon; the elementary actual coefficient substitution identity uses only these nonnegative indices. Thus replacing A by a preserves the coefficient in the ambient model. Genuine coefficient certificates by §1's actual algorithm are retained for every such n.

If Q_P≠0, E985 §3 gives actual polynomial-size unary index n (with bound polynomial in its literal h,d) and actual computation certifying [X^n]Q_P(X,B)≠0. This witness index and all computation rows are retained. The same A=a matching and elementary coefficient substitution identity then give precisely the coefficient of P(X,C) at that index. The actual genuine computation using §1 is retained. Therefore the cut has the exact dichotomy, for every retained literal P:

    P is a genuine total coefficient relation on C  iff  Q_P=0,
    P has an actual nonzero coefficient witness      iff  Q_P≠0.

The right sides are actual finite decidable polynomial identities with designated package a, not mere absence/presence of internal derivations. More strongly, there is a uniform fixed polynomial bound in L+L_P on the unary mismatch index for every relation failure in that model. In the standard structure no nonzero relation exists at all; the model's nontrivial relations have coefficients depending on the retained nonstandard a package. One must NOT say the same nonzero standard polynomial relation has become true: every standard false relation has an ordinary finite standard witness, which every cut retains. This is why the actual translations are essential.

## 3. Actual finite generation and certificate strength

Define the ordinary fixed parametrization ideal

    I = ker(k[X,Y_1,…,Y_s] → k[X,Z_1,…,Z_r], Y_i ↦ f_i(X,Z)).

It is prime (target is a domain), standard finite-generated by Noetherianity, and can be computed by elimination of Z from the fixed graph ideal (Y_i−f_i(X,Z)). Choose a fixed Gröbner basis G of I in a degree-compatible order (e.g. graded lexicographic order) in the fixed X,Y variables. No effective uniform bound in variable parametrizations is claimed: G is a fixed finite standard object for the chosen f.

Let P⁺(X,Y)=P(X,Y+a(X)). Then Q_P equals P⁺(X,f(X,Z)). By elementary transfer, every retained P satisfies

    Q_P=0 iff remainder_G(P⁺)=0.

Indeed this is the ordinary *uniform over finite polynomials* Gröbner basis/kernel equality, stated in the elementary expansion using actual finite polynomial routines. No claim that bare PV₁ independently proves that Gröbner basis theorem. Its actual division certificates are retained as follows. P⁺ has literal total degree bounded by h+d+d max deg a_i, polynomial in L+L_P; its actual dense size is fixed-power polynomial in that bound. In degree-compatible division every nonzero reduction removes the current leading monomial and introduces only strictly smaller monomials of no greater total degree; moving a nondivisible term to remainder also removes it. With fixed s+1 variables, there are only (D+1)^(s+1) monomials up to degree D. Thus all steps, quotient coefficients, remainder, and literal traces have polynomial size in L+L_P. The certificate for zero remainder is an actual identity P⁺=Σ_g H_g g with retained literal quotients. Translating back gives

    P(X,Y)=Σ_g H_g(X,Y−a(X)) g(X,Y−a(X)),

again with actual polynomial-size literal expansions and checkable coefficient arithmetic. Hence the model's exact coefficient-relation ideal is generated in this genuine finite-certificate sense by the translated finite Gröbner basis of the fixed affine image. A nonzero remainder certifies nonmembership using actual division, and §2 provides an actual small nonzero coefficient of P on C. The claim concerns actual retained polynomials and their ordinary literal ideal identities, not an internally constructed infinite ring or nonstandard infinite variety.

Over k(X), polynomial translation by a(X) is an invertible affine change in the Y coordinates. The fixed ideal's algebraic matroid, dimension, and affine coordinate-ring structure are thus genuinely modeled **through this complete coefficient-relation profile**. We do not assert a separate internal Hilbert polynomial theorem or identify projective closures under X-dependent translations. For each fixed subset J, its independence over k(X) is equivalent to injectivity of the restriction of the parametrizing substitution to k[X,Y_i:i∈J]. If injective, ordinary injectivity transfers for all finite P, a-shift is invertible on just those variables, and §2 gives genuine small nonzero coefficient witnesses for every retained P; if noninjective, choose one fixed nonzero relation R of the parametrization, and R(X,Y−a(X)) is a genuine nonzero retained relation on C_J. This yields its exact algebraic matroid profile in the same model.

## 4. A non-linear matroid over every field: Ingleton's eleven polynomial coordinates

Take p=2, r=3, s=11, fixed parametrization over F₂ of the following functions of x,y,z:

    x, y, z, xy, xz, yz, x+y, x+z, y+z, xyz, x+y+z.

This is the classical example of Ingleton (1971), reported with the explicit list in Oxley, *Matroid Theory*, 2nd ed., Example 6.7.9, [p.216–217](https://www.math.ens.psl.eu/~benoist/refs/Oxley.pdf). We need only its two restrictions, which can be checked self-containedly:

* The seven linear forms x,y,z,x+y,x+z,y+z,x+y+z have algebraic independence exactly when their coefficient vectors are linearly independent over F₂. A supporting fixed invertible minor gives a right inverse (over F₂ and hence F₂(X)); dependent rows yield a nonzero linear polynomial relation. Their matroid is the Fano vector matroid.
* The seven monomials x,y,z,xy,xz,yz,xyz have algebraic independence exactly when their exponent vectors are linearly independent over Q. If rationally dependent, clear denominators to an integer relation and split its positive/negative parts to obtain a nonzero binomial relation over EVERY field. If independent, distinct monomials in those seven generators map to distinct exponents of x,y,z, so no polynomial cancellation, independent of characteristic. Their rank matroid is that of the seven analogous column vectors over Q, i.e. the non-Fano vector matroid: in particular the trio xy,xz,yz is independent (its 3×3 exponent determinant has magnitude 2), whereas x+y,x+z,y+z is dependent in char 2.

To see the incompatibility in any common linear representation, normalize the first three basis columns to e₁,e₂,e₃. The incidences with the coordinate lines force representatives of the next three columns of either seven-point configuration to have forms (1,a,0),(1,0,b),(0,1,c), with a,b,c≠0. The seventh column is on each line generated by one of these columns and the missing basis column. Its first coordinate is nonzero because otherwise it would lie in the wrong coordinate plane. Scale it to first coordinate 1. The first two incidence conditions force its other coordinates to be a,b, and the last forces b=ac. Rescale coordinates by (1,a^−1,b^−1) and individual columns to get the three pair columns (1,1,0),(1,0,1),(0,1,1) and seventh (1,1,1). The pair-column determinant is −2. Thus a linear representation of the Fano restriction requires characteristic 2, whereas that of the non-Fano restriction requires characteristic ≠2. No field satisfies both. This argument only uses the specified incidence relations and the independence of x,y,z.

By §§1–3, the ELEVEN FIXED SERIES formed by adding their distinct rare A perturbations to these actual polynomial combinations of three robust B directions are freely independent in standard arithmetic, and in a common endpoint cut have exactly this genuinely non-linearly-representable algebraic matroid. Both seven-point restrictions retain their distinct prescribed dependent and independent triples with genuine relations and witnesses. For example, the two displayed trios have opposite profiles inside the cut, although both trios are standardly independent. There is no hidden change of scalar characteristic, no rank approximations, no linearization assumption.

Indeed the full model relation ideal has a particularly explicit finite generating list in this example: because the first three functions are the parameter coordinates, I is generated by the eight relations Y_i−f_i(Y_1,Y_2,Y_3), where i ranges over the eight noncoordinate functions. The elementary substitution proof is polynomial telescoping: replacing each Y_i by f_i in sequence, the difference is a multiple of Y_i−f_i using the finite difference-of-powers identity, and the final residual polynomial in the first three Y variables is zero iff the parametrizing substitution vanishes. Translating by a gives eight genuine retained relations, and all model relations have actual finite polynomial combination certificates in those eight. No claim that this fixed generating list is a Gröbner basis for the degree order; §3 supplies the separate general Gröbner argument.

## 5. Logical significance and boundaries

For each fixed designated sublist J the literal supplied sentences Indep_J and ¬DepTot_J from E985 use actual coefficient computations W, true nonzero/zero checks, and genuine coefficients at either unary or binary index. Standardly all C are independent. For each parametrically dependent subset the common actual cut falsifies both sentences and positively realizes DepTot_J. Thus they are unconditionally independent in the sound joint canonical theories (PV₁, translated TV⁰, etc., exactly as Z800/Z820 specify). Every condition stating a fixed dependent circuit is missing is standard true and false in this same model; every parametrically independent subset remains genuinely independent there. The finite ideal certificate property and specific exact 11-element profile are stronger than independently assigning algebraic degrees series by series, and stronger than E985's linear-matroid-only profile.

But the ordinary assertion that Ingleton's matroid is algebraic and not linear is classical, and the model construction remains a canonical length-initial feasibility mechanism. The affine polynomial parametrization case intentionally excludes arbitrary algebraic matroids needing nonrational field extensions; no proof that such extensions have compatible compressed coefficient algorithms. It does not realize arbitrary nonalgebraic matroids or violate characteristic-specific matroid theorems in ordinary algebra. No generic circuit lower bound, SAT result, or class separation. Novelty of this exact bounded-arithmetic nonlinear coefficient ideal profile is not cleared.

Sources: classical Ingleton example as explicitly given in Oxley [Example 6.7.9](https://www.math.ens.psl.eu/~benoist/refs/Oxley.pdf); for context, Bollen, Draisma and Pendavingh, [Algebraic matroids and Frobenius flocks](https://doi.org/10.1016/j.aim.2017.11.006), Adv. Math. 323 (2018), 688–719, studies the distinction of linear and algebraic matroids in positive characteristic and Lindström valuations. E995 does not assume a Jacobian test in characteristic p; the monomial independence argument explicitly handles inseparability. Standard Gröbner ideal membership and the gap bounds of E985 are prior methods; the proposed new combination is exact polynomially parametrized relation ideals with surviving genuine coefficient witnesses and a simultaneous non-linear-matroid opposite model.

**Finite exact controls.** [experiments/nonlinear995.py](../../experiments/nonlinear995.py) PASS: 1,143 actual nonlinear substituted coefficient computations (binary digit DP versus independently composed sparse Cauchy series, using p=2,3 and products including X-dependent terms); 30 actual shifted Gröbner divisions on the 11-coordinate graph with explicit quotient identities and comparison against direct parameter substitution; all 35 triples in the common seven-column configuration compared over F₂ and Q, confirming exactly the single relaxed line. These are finite controls of the claimed arithmetic mechanisms, not formal verification of compactness or a materialization of the huge rare blocks.
