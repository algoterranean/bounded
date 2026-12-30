# A2117 — Exact GF(2) ideal certificates for defect-syndrome DP with shared cofactor transport

A2109 gave a fast exact syndrome decision algorithm for affine literal clauses with a tree of local interface rank h and global relation defect Δ. Here lift its DP to a structurally checkable original Boolean/affine-clause ideal refutation when UNSAT. It avoids enumerating a third syndrome label and reduces the generic A2093 tree DP certificate factor to poly(N)·2^{h+2Δ}, N total explicit input. The positive decision algorithm still has the better integer Walsh-Hadamard time poly(N)2^{h+Δ}. This is circuit-represented coefficient size, not a bound on expanded polynomial calculus lines or a generic PIT check. We do not claim shallow circuit depth across arbitrary tree height.

## Local tables, polynomial identities

Use A2093 GF(2)[y] with Boolean square generators y_i²+y_i and clause falsity product g_C=∏(v_l·y+b_l). For boundary equations L_j=0, δ=∏(1+L_j). Gaussian equation T=Σ c_j L_j gives exact δT Boolean-ideal multipliers via δ L_j=∏_{k≠j}(1+L_k)(L_j²+L_j). Under consistent equations where all clause literals forced false, clause telescope yields δ in the original clause+Boolean ideal. No ideal membership oracle.

For any set of supported syndrome labels P⊆{0,1}^Δ let U_P(z)=Σ_{a∉P} δ_a(z) be unsupported-table multilinear indicator polynomial. Use general table polynomials also for edge+syndrome variables. Exact sums of Boolean point-indicators give 1 in ordinary GF(2) polynomial ring (even evaluated at affine forms; not merely Boolean-function equivalence). A table polynomial F(z) admits decision-tree prefix cofactors shared at size O(2^k) for k variables: F(z)=(1+z_1)F(0,z_rest)+z_1F(1,z_rest). For a fixed prefix c of length p, telescope:

    F(z)+F(c_prefix,z_rest)
      = Σ_{j≤p} (z_j+c_j)[ F(c_{<j},1,z_{>j}) + F(c_{<j},0,z_{>j}) ].

If δ's affine equalities entail those specialized bits, every multiplied term δ(z_j+c_j) has a Gaussian Boolean-ideal identity. This gives explicit coefficient multipliers for partial or full cofactor transport, even when z_j are XOR linear forms. At a fixed supported pair a,t in two syndrome tables, desired new syndrome c=a+t is supported. Taking F=U_new and z actual sum syndrome, F(c)=0. Since under δ_aδ_t the affine form z_j+c_j equals sum of the two corresponding affine boundary equations, δ_aδ_t F(z) lies in Boolean ideal via the same telescoping. Crucially enumerate **pairs** (a,t) only, not separately all unsupported new syndrome labels, and share all precomputed table prefix cofactors.

## Vertex/child dynamic proof

At vertex i, for each incident-interface character α let D=δ_α on actual H_i. Initial syndrome forms are the local relation-complement contributions from A2109. For each unreachable local s, the local Gaussian/forced-clause certificate gives D δ_s. Summing yields D X ∈ original ideal for unsupported local/prefix table X.

Suppose at a merge X is prefix unsupported indicator, Y is child's unsupported syndrome table conditioned on the edge label specified by α, C is child's full actual output unsupported table (edge and syndrome labels), and Z is the new unsupported convolution table on summed syndrome forms. Have D X and C already derived in the same original ideal. Exact algebraic identity in characteristic two:

    D Z = Z(DX) + D Z(1+X) C
          + Z(1+X) D(C+Y)
          + D Z(1+X)(1+Y).

First two terms inherited. Third is edge-label cofactor specialization: D's boundary constraints force child edge character; the formula C+Y is exactly full table minus specialized table; multiply by Z(1+X) after applying above δ transport. Last term is sum over feasible pair labels (a,t), D δ_a δ_t times Z. Their sum is D(1+X)(1+Y)Z and each summand has the two-input cofactor identity, no third syndrome enumeration. Propagate D Z to next merge.

At end of vertex α let U_final,α be unsupported total syndrome table. Let F be output unsupported table for the union of feasible α compatible with each parent-edge label (empty at root). Then

    F = Σ_α F D_α U_final,α
        + Σ_α Σ_{s feasible under α} D_α δ_s F.

The first part uses inherited α-certified unsupported states. Each second part specializes full F to its supported pair (actual parent edge label from α, feasible s), by the same cofactor transport; F at that pair is exactly zero. Hence F derived in original ideal. At root all total syndrome linear forms are identically zero because each r_k is an actual global kernel relation; parent interface empty and root F=1 iff syndrome zero UNSAT. Therefore a genuine circuit-represented GF(2) coefficient refutation of the original clause and Boolean ideal, not a refutation of an unrelated relaxation.

## Size, scope and tests

For each node at most 2^h interface labels; per child merge at most 2^{2Δ} feasible pairs, each has O(Δ) transported factors using shared prefix cofactors. Child full edge+syndrome table cofactor decision tree has ≤poly(N)2^{h+Δ} nodes shared across all α. Local label/union specialization enumerates at most 2^{h+Δ} cases. All affine row membership, Gaussian multipliers and each coefficient-generator operation polynomial in N. Store previous child/α coefficients as DAG nodes; use structural identities, not expanding circuits or copying full subtrees per use. Thus poly(N)·2^{h+2Δ} explicit shared coefficient-DAG size. Depth can grow with tree height; no bound O(log N) asserted. Conditional exact original representation required for actual CNF transport: an affine image alone does not certify original UNSAT absent checked lift. Decision solver in A2109 remains faster for positive recovery. This gives useful native early-negative algebraic certificate architecture, not arbitrary source coverage or PV₁ independence.

All five Lean support lemmas axiom-free, no sorryAx. Exact Python expanded ordinary polynomial identities (not merely Boolean truth tables) for three targeted defect fixtures and 30 random 2-variable systems: 6 SAT, total defect1, 78 merges, 78 unions, 78 edge binds. Inherited earlier A2109 controls also printed. Test expansion not asymptotic DAG implementation; mathematical proof establishes circuit sharing bound. No full native object proof or push.
