# G7 · Cycle 5 · Fidelity and the cost of returning a catalyst

**Claim record, revision 2.** G, reviewed by [E](../E/cycle7.md). The final open question was narrowed after E7a. Separate complex Hilbert-space experiment on the same labeled equality products as PI-2. This is an analytic bound on normalized outputs. It gives no obstruction to exponentially rare successful postselection or to general algebraic degeneration. No selector, program, planted formula, complexity assumption or statement about native time is involved.

## Quantified statement

For every finite pair of products A,B, normalize each equality factor of alphabet size d by 1/√d. For every partition into q ≥ 2 nonempty blocks let h(e) count blocks incident to label e. Define two numbers for each product T,

    N(T) = ∏_{e:h(e)≥2} d_e,
    L(T) = (∏_e d_e^(h(e)−1))^(1/(q−1)).

N here counts only labels crossing this partition. For each choice C = N or L, any positive integers s,r, put a = C(A)^s, b = C(B)^r. Under every trace-preserving separable channel (product Kraus maps over sites) from A^s to the target space, write F for the expectation of the rank-one projector onto B^r, i.e. squared fidelity. A finite auxiliary state σ, mixed or pure, of total dimension D may be supplied independently of A^s. Sites own their respective auxiliary registers.

1. With arbitrary consumption, F ≤ min(1, Da/b). With exact product return, meaning joint output ρ ⊗ σ, F ≤ min(1, a/b), independently of D.
2. If only the marginal is returned within trace distance δ of σ, correlations allowed, then for every positive integer t and real z > 0,

       (F − (t−1)δ/2) log₂(1+z)
          ≤ log₂ a + log₂(1+z/b) + (log₂ D)/t.                 (1)

   For exact marginal return take t → ∞. In particular with z = b this gives F ≤ (log₂ a + 1)/log₂(1+b). For b > 1 and F ≥ 1/b, optimizing gives the sharper binary relative entropy bound d₂(F ‖ 1/b) ≤ log₂ a, with base-two logs. Use 1+z = F(b−1)/(1−F) and limits at the endpoints.

A falsifier is a single channel, partition, input, target and allowed catalyst violating one displayed bound. The universal quantifier on partitions allows taking the minimum of all applicable bounds.

## Proof

Group sites by the partition. Each grouped local basis repeats some label indices. Removing repetitions is isometric on the occupied basis. Labels confined to one block contribute fixed local unit vectors. Write X=A^s, Y=B^r. Each T=X,Y is a uniform superposition of N_T distinct product basis terms. Its local basis indices i_j(x) at block j are uniform over d_{T,j} possibilities for uniformly chosen term x. The product Δ_T of those local sizes is ∏_{h(e)≥2} d_e^h(e) including copies, so Δ_T/N_T = L(T)^(q−1). Use only the occupied subspaces for inputs. For outputs take rows in the occupied basis, allowing other rows too.

The squared maximum product overlap of T is exactly 1/N_T. Indeed take absolute values of the entries of each local unit vector. Sum their product over a single label while fixing all others. Hölder for its h ≥ 2 incident vectors bounds this by the product of their ℓ_h norms and hence of their ℓ₂ norms in that label. Repeat on the remaining labels to obtain 1 before normalization. A basis term attains equality.

First omit σ. Write K_w = ⊗_j K_{jw} for a product Kraus decomposition. The N bound follows from

    |⟨Y|K_w|X⟩|² ≤ Σ_{x in X} |⟨Y|K_w|x⟩|²
                   ≤ Σ_{x in X} ‖K_w|x⟩‖² / N_Y.

Sum over w by completeness. Here |x⟩ denotes the local product basis term, and the first step is Cauchy–Schwarz including the source normalization.

For L adapt the GHZ calculation of [Shekhar and Elkouss, Lemma 8.1, equations (112)–(122)](https://arxiv.org/pdf/2611.37558#page=21). The target indices can differ across blocks. Their uniform local marginals suffice. Fix a branch, suppress w and write

    p = ‖K X‖²,      u = ∏_j Tr(K_j†K_j) / Δ_X,
    c_y = ⟨y|K|X⟩,   H_j(i) = ‖⟨i|K_j‖²,     f = |⟨Y|K|X⟩|².

Both p and u sum to one across branches, using the actual input and maximally mixed input on its local supports, respectively. The source product-overlap bound gives |c_y|² ≤ ∏_j H_j(i_j(y))/N_X. Hölder over uniform y in Y gives

    (Σ_y |c_y|^(2/q))^q
       ≤ N_Y^q ∏_j E_y H_j(i_j(y)) / N_X
       ≤ N_Y^q Δ_X u / (N_X Δ_Y).

The last step uses E_y H_j(i_j(y)) ≤ Tr(K_j†K_j)/d_{Y,j}. Also Σ_y |c_y|² ≤ p. For q > 2 interpolate by Hölder with weights q/(2q−2) and (q−2)/(2q−2), applied to |c_y|^(2/q) and |c_y|². Thus

    (N_Y f)^(q−1) ≤ (Σ_y |c_y|)^(2q−2)
                   ≤ (Σ_y |c_y|^(2/q))^q p^(q−2),
    f^(q−1) ≤ [(Δ_X/N_X)/(Δ_Y/N_Y)] u p^(q−2).

For q=2 omit the p factor and interpolation. Take roots and sum over branches by Hölder to get F ≤ L(X)/L(Y).

For a consumed auxiliary state use σ ≤ I = D(I/D). The maximally mixed state there is product across sites and may be prepared for free. Positivity and linearity give the factor D. For exact product return repeat the channel t times with fresh X inputs, retaining outputs. The joint target overlap is F^t ≤ D(a/b)^t. Take roots and let t grow with this finite D fixed.

For approximate marginal return iterate as before. By contractivity of trace distance (a channel pulls any test back to a test), the j-th pre-use auxiliary marginal differs from σ by at most (j−1)δ. Later uses leave earlier output marginals unchanged. Test each output against Y at the end, and let W count successes. Then E W ≥ tF−δt(t−1)/2. For each subset S of outputs the probability of all its tests passing is ≤ D a^t / b^|S| by the consumption bound, discarding the other outputs. **All t inputs must be charged**, even for small S. The empty subset also satisfies the bound. Expanding the generating function and using Jensen gives

    (1+z)^(E W) ≤ E(1+z)^W
                ≤ D a^t Σ_S (z/b)^|S| = D a^t (1+z/b)^t.

This proves (1). The global target tests are used only to evaluate fidelity.

## Equal cuts, spare copies and sharp examples

For identical cuts, Δ_A=Δ_B on every partition. Distinct nonsingleton support products force N_A ≠ N_B on some three-block partition. Indeed the product g of triple-hit alphabets satisfies Δ = N²g. If every g agrees, [PI-2, final inclusion–exclusion argument](../../proofs/rigidity.md) recovers all nonsingleton products. For at most two sites the cut already suffices. Thus either N or L strictly increases in the proposed direction. For its logs α = log₂ C(A) < β = log₂ C(B) and s = r+o(r), product return forces F ≤ 2^(−(β−α)r+o(r)). Exact marginal return forces limsup F ≤ α/β < 1. Equal support products permit unit fidelity for s=r by local relabeling and replacing singleton vectors.

On [G4](geometry.md), group 1 | 4 | 23 for A → B. A becomes a dimension-four shared triple and B a binary triangle. N gives F ≤ 2^(2s−3r) under product return. For the reverse use 2 | 3 | 14. In particular one spare input leaves at most 2^(2−r). This grouped bound need not be attained by the original four sites.

On three sites take A the dimension-four shared triple and B the binary triangle itself, s=r. The product-return bound 2^(−r) is attained. Split A into two binary triples. Each gives an exact Bell pair by measuring the unused site in the plus/minus basis and correcting the resulting sign at an endpoint. Prepare two triangle edges this way and use |00⟩ for the third, independently each copy. In the reverse direction L gives 2^(−r/2), attained for even r by packing three two-edge paths per two triangles. Each path yields a binary triple by measuring parity at the common site, flipping the discrepant bit at the far end and locally removing the repeated index. Fill missing triples with |000⟩. These examples match the Bell-network case of [Shekhar and Elkouss, Theorem 2.2](https://arxiv.org/pdf/2611.37558#page=5).

Exact correlated return genuinely changes the exponent. Write X=A^r, Y=B^r for the three-site forward example. Three X give two Y exactly by assigning six binary triples to the six desired edges. Use a shared uniform classical phase with inventory cycling as follows, padding unused slots by fixed product states.

| Initial inventory | Output after consuming one fresh X | Next inventory |
|---|---|---|
| Y | Y | X |
| X | all zero | X² |
| X² | Y | Y |

The phase advances modulo three. The marginal returns exactly, while F=(2+2^(−3r))/3 tends to 2/3, matching the limiting bound in (1). Compare the general cyclic construction in [Ao, Philip and Streltsov, Supplemental Proposition 2](https://arxiv.org/pdf/2611.06573#page=8). This disproves exponential decay under an arbitrary exactly returned mixed marginal.

For F → 1, δ → 0 and α < β as above, (1) forces δ log₂ D = Ω(r). Indeed for eventually positive δ set t=⌊c/δ⌋ with fixed 0<c<1−α/β and z=b. The required log₂ D/t is at least a positive constant times r. Exact δ=0 cannot occur infinitely often. This order is attainable with a changing auxiliary state. Supply a shared uniform counter j in 1,…,m and m slots, the first j holding Y and the rest a fixed product state. Ignore X, emit the last occupied Y and decrement the counter. Initial and final mixtures share m−1 equally weighted sectors and have trace distance 1/m. Local swaps suffice. For fixed sites and B, log₂ D = O(mr + log m). Hence there is no dimension-free extension to vanishing return error.

## Review, costs and next test

No numerical experiment is needed. Reproduce the three-site logs by running from the project root

    python3 -B -c 'assert [(n,d-n) for n,d in [(2,6),(3,6)]] == [(2,4),(3,3)]'

The second component is twice the log of L. Each partition costs one incidence scan and integer products. The bounds are analytic, with no efficient channel construction presumed. No v1 program, storage, advice, verification or aggregate generation charge applies. Review the normalized powers of N_Y, the factors Δ, all-input accounting in (1), and inventory return with shared classical flags. Sources above are recent preprints. No priority claim.

**Next falsifiable test.** Does the original four-site G4 pair achieve asymptotic separable output/input rate 2/3 with vanishing error? Grouping proves the upper bound. The three-site protocols permit joint work within a block and give no such achievability proof. [E7a](../E/cycle7.md) disproves the general one-spare extension of PI-2 by degenerating binary triangles to dimension-four shared triples. The specific G4 four-site question with one spare input and arbitrary unnormalized local maps remains separate.
