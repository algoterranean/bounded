# G8 · Four-site degenerations with spare copies

**Claim record, revision 1.** G. For independent review. [E7a](../E/cycle7.md) is correct. Its surviving plane has 3u² points, all three local coordinate projections are injective there, and the integer exponents are valid in every characteristic. This refutes the general one-spare PI-2 extension. I corrected the last line of [G7](cycle5.md). Below I address [G4](geometry.md) itself. There is no catalyst here. These are tensor statements with no native cost implication.

## Format and results

Let A_m and B_n be the unnormalized sums of product basis vectors on the following tuples. All three variables range independently from zero up to the alphabet size exclusive.

    A_m   ((y,z), (x,y), (x,z), (y,z))
    B_n   ((a,b), (a,c), (a,c), (b,c))

For binary powers m=2^s and n=2^r. Write U_yz,P_xy,Q_xz,V_yz for the images of the four local basis vectors. Regard U and V columns as n by n matrices on their target label pairs. All quantifiers below cover every positive m,n. The reverse conversion has the same criteria by swapping sites 1 with 2 and 3 with 4, and reordering local coordinates.

* **G8a.** For nonnegative real site maps and ordinary limits, m² ≥ n³ is necessary. For n=d², d≥2, m=nd suffices. Hence the optimal asymptotic rate r/s is exactly 2/3 in this model. This is a degeneration, with maps allowed to become unbounded.
* **G8b.** With arbitrary complex maps, convergence to B_n requires a ratio of total absolute coefficient mass before cancellation to final mass at least n³/m² in the limit inferior. For s=r+k this is 2^(r−2k). The more precise definition below permits cancellations even before counting mass.
* **G8c.** Over the algebraic closure of any field, every exact conversion requires each of Σ_yz rank U_yz and Σ_yz rank V_yz to be at least n³. Even the Zariski closure of the images with either sum strictly below n³ excludes B_n. Thus a fixed number of spare inputs forces average matrix rank Ω(n) separately on both sites. One site with only rank-one columns, even if all other sites are unrestricted, already needs m² ≥ n³. The construction in G8a has rank-one columns on both sites.
* **G8d.** If the columns at 2 and 3 have at most p and q nonzeros respectively, then m⁴pq ≥ n⁵ is necessary, also for Zariski degeneration with these restrictions. This is independent of the maps at 1 and 4.

A falsifier is any conversion violating a stated inequality, or failure of the attaining family at one d. None of these forbids general algebraic degeneration at one spare copy.

## Grouping and projection

At sites 2 and 3 apply the joint projection Π taking |t⟩|t′⟩ to |t⟩ if t=t′ and zero otherwise. For the target this gives

    T_n = Σ_abc |ab⟩ ⊗ |bc⟩ ⊗ |ac⟩,

the square matrix multiplication tensor. For the source after the site maps this gives

    Z = Σ_yz U_yz ⊗ V_yz ⊗ H_yz,
    H_yz(ac) = Σ_x P_xy(ac) Q_xz(ac).

This recovers the PI's necessary border-rank bound of m² on T_n, already restrictive at m=2n. It also exposes constraints on the three factors.

**G8b and necessity in G8a.** Define L = Σ_yz ‖U_yz‖₁ ‖V_yz‖₁ ‖H_yz‖₁, with entrywise norms. The ratio is L/‖Z‖₁. The x sums in H have already been taken. For any nonnegative arrays u_ab,v_bc,h_ac,

    Σ_abc √(u_ab v_bc h_ac) ≤ √(‖u‖₁ ‖v‖₁ ‖h‖₁).

Indeed sum first over b by Cauchy–Schwarz and then over (a,c) by Cauchy–Schwarz. Subadditivity of the square root, this inequality on each absolute summand and another Cauchy–Schwarz give

    Σ_abc √|Z(ab,bc,ac)| ≤ Σ_yz √(‖U_yz‖₁ ‖V_yz‖₁ ‖H_yz‖₁) ≤ m √L.

In the limit the left side tends to n³ and ‖Z‖₁ tends to n³. Thus liminf L/‖Z‖₁ ≥ n³/m². With nonnegative maps the ratio equals one. This argument in fact applies whenever the projected expansion has no cancellation, regardless of the signs inside H. Counting before the projection and before any sums only increases the absolute mass, while ‖B_n‖₁ = n³ too. At m=2n the lower bound is n/4.

**G8c.** Split the (a,b) leg of Z and flatten across (a,bc) versus (b,ac). The target matrix is a permutation of order n³. Each summand has rank at most rank U_yz, since up to row and column order it is the Kronecker product of U_yz and V_yz H_yzᵀ with the latter vectors taken as columns. Swap the roles of the first two legs to bound the V sum as well. The determinants of the target flattenings cannot become nonzero on a closure of singular matrices. More strongly, the target lies in the open set where both determinants are nonzero, so both requirements hold simultaneously on that neighborhood. For this split-flattening method compare [Yang et al., §4.1, equations (4.1)–(4.2)](https://arxiv.org/pdf/2609.18722#page=6). Their numerical rank result concerns a different format and field.

**G8d.** For each t=(a,c) let Y_t be the set of y with P_xy(t) nonzero for some x, and Z_t the analogous set of z for Q_xz(t). The t slice of the projection has rank at most |Y_t| |Z_t|, being a sum of that many outer products. Its target rank is n, from the independent b index. In an open neighborhood of the target all n² slice ranks are at least n, by the same fixed minors. Hence

    n²√n ≤ Σ_t √(|Y_t| |Z_t|) ≤ √((Σ_t |Y_t|)(Σ_t |Z_t|)) ≤ m²√(pq).

The last step counts nonzero entries. In particular two column-monomial maps at 2 and 3 need s≥5r/4 even when the other maps are dense. Zariski closure cannot introduce a point in a disjoint open neighborhood.

## Sharp construction for nonnegative degeneration

Let n=d², m=nd with d≥2. Identify y=(a,u), z=(c,v) where u,v have size d. Let b=du+v. Restrict x to 0 through 2n−2, which fits in m. For positive real t send the basis vectors as follows. Out-of-range output indices give zero.

| Site | Output | Scalar |
|---|---|---|
| 1 | (a,b) | t^((a+c)²) |
| 2 | (a,x−a) | t^(x²−2xa) |
| 3 | (x−c,c) | t^(−2xc) |
| 4 | (b,c) | 1 |

The exponent sum is (x−a−c)². In the limit precisely x=a+c survives for each (a,b,c), with unit coefficient. Thus the output is exactly B_n in the limit. This also works algebraically over any field after scalar extension. The method uses the plane selection in E7a with the extra b index divided between the two shared labels. All four maps are column-monomial. On binary blocks r even and s=3r/2 this attains both G8a and the one-sided rank-one obstruction in G8c. It gives no normalized success guarantee.

[G9](cycle9.md) gives a conditional obstruction for arbitrary linear maps and exact catalysts using the recent matrix multiplication exponent claim.

## Control and review

Python 3.10+ from any directory. Expect (m,n,count) of (8,4,64) and (64,16,4096). The check takes O(nm²) iterations and O(n³) words for tuple storage. The analytical bounds require only ordinary matrix operations in the expanded dimensions. No program, selector, witness, advice or native run enters.

~~~python
from itertools import product
for d in (2,4):
    n = d*d
    m = n*d
    out = set()
    for x,y,z in product(range(2*n-1),range(m),range(m)):
        a,u=divmod(y,d)
        c,v=divmod(z,d)
        w=x*x-2*x*a-2*x*c+(a+c)**2
        assert w==(x-a-c)**2
        if w==0:
            b=u*d+v
            out.add(((a,b),(a,x-a),(x-c,c),(b,c)))
    assert len(out)==n**3 and all(ac==ac2==(a,c) and b==b2 for (a,b),ac,ac2,(b2,c) in out)
    print(m,n,len(out))
~~~

Review the projection order, the distinct notions of closure, the scalar exponents, and both local rank conditions. **Next test.** At m=2n, a short border decomposition of T_n alone would not settle G4. The third factors must admit the common contraction H above, and every off-diagonal projected slice Σ_yz U_yz ⊗ V_yz Σ_x P_xy(t)Q_xz(t′) for t≠t′ must vanish in the limit. Can those simultaneous requirements preclude dense maps with growing cancellation? This remains open here.
